import MockTheta.MockThetaConjectures.PhiPsi

/-!
# Dyson's rank formula and the function `A(z, x, q)`

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.4 The function `g(x,q)` and its Appell–Lerch form.

Proves Dyson's rank generating function formula for `g` (`p9:prop:g-rank`), defines the
meromorphic function `A(z, x, q)` (`p9:def:A`), shows that `g` is the constant term of `A`
(Hickerson Thm. 2.1, `p9:thm:A-ct`), and proves Hickerson's Theorem 2.2, the expansion of `A`
(`p9:thm:A-expansion`).

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.dysonR`, `g_rank` — Dyson's rank formula.
* `MockTheta.MockThetaConjectures.Hickerson.A` — the function `A(z, x, q)`.
* `MockTheta.MockThetaConjectures.Hickerson.A_shift_q3` — the functional equation of `A` (`p9:eq:A-fe`).
* `MockTheta.MockThetaConjectures.Hickerson.g_constant_term` — `g` as a constant term.
* `MockTheta.MockThetaConjectures.Hickerson.A_expansion` — Hickerson's Theorem 2.2.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.4.3`, `10.4.4`,
`10.4.5`, `10.4.6`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Row 10.4.3: `g` as a rank generating function (`p9:prop:g-rank`) -/

/-- Dyson's rank generating function `ℛ(x; q) := ∑_{n ≥ 0} q^{n²} / ((xq; q)_n (q/x; q)_n)`
(`p9:prop:g-rank`). -/
noncomputable def dysonR (x q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (x * q) q n * qPochhammer (q / x) q n)

/-- **Proposition 10.4.3** (`p9:prop:g-rank`).
For `0 < ‖q‖ < 1`:
1. If `x ≠ 0` and `∀ k : ℤ, x ≠ q ^ k`, then `g x q = x⁻¹ * (-1 + dysonR x q / (1 - x))`.
2. `Phi q = -1 + dysonR q (q ^ 5) / (1 - q)` and `Psi q = -1 + dysonR (q ^ 2) (q ^ 5) / (1 - q ^ 2)`. -/
theorem g_rank {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ {x : ℂ}, x ≠ 0 → (∀ k : ℤ, x ≠ q ^ k) →
      g x q = x⁻¹ * (-1 + dysonR x q / (1 - x))) ∧
    Phi q = -1 + dysonR q (q ^ 5) / (1 - q) ∧
    Psi q = -1 + dysonR (q ^ 2) (q ^ 5) / (1 - q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hform : ∀ (x p : ℂ), g x p = x⁻¹ * (-1 + dysonR x p / (1 - x)) := by
    intro x p
    have hsum : (∑' n : ℕ, p ^ (n ^ 2) / (qPochhammer x p (n + 1) * qPochhammer (p / x) p n)) =
        dysonR x p / (1 - x) := by
      rw [div_eq_mul_inv (dysonR x p), dysonR, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [MockTheta.BaileyChain.qPochhammer_succ_left, mul_assoc, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    simp only [g, hsum]
  refine ⟨fun _ _ ↦ hform _ _, ?_, ?_⟩
  · rw [Phi_eq_g hqne, hform q (q ^ 5), ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
  · have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hqne
    rw [Psi_eq_g hqne, hform (q ^ 2) (q ^ 5), ← mul_assoc, mul_inv_cancel₀ hq2, one_mul]

/-! ### Row 10.4.4: The function `A(z, x, q)` (`p9:def:A`) -/

/-- **Definition 10.4.4 (`A`)** (`p9:def:A`, Hickerson Def. 2.1).
For `0 < ‖q‖ < 1` and `x, z ∈ ℂˣ \ q^ℤ`:
`A(z, x, q) := J₁(q)² j(xz, q) j(z, q³) / (j(x, q) j(z, q))`. -/
noncomputable def A (z x q : ℂ) : ℂ :=
  Jprod 1 q ^ 2 * j (x * z) q * j z (q ^ 3) / (j x q * j z q)

/-- Functional equation `(p9:eq:A-fe)` for `A`: `A(q³ z, x, q) = -x⁻³ z⁻¹ A(z, x, q)`. -/
lemma A_shift_q3 {z x q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) (hz : z ≠ 0) :
    A (q ^ 3 * z) x q = -x ^ (-3 : ℤ) * z⁻¹ * A z x q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have h1 : j (x * (q ^ 3 * z)) q =
      -(q ^ 3)⁻¹ * x ^ (-3 : ℤ) * (z ^ 3)⁻¹ * j (x * z) q := by
    rw [show x * (q ^ 3 * z) = q ^ (3 : ℤ) * (x * z) by rw [zpow_ofNat]; ring,
      j_shift_zpow hq0 hq1 (mul_ne_zero hx hz) 3]
    rw [show (3 : ℤ) * ((3 : ℤ) - 1) / 2 = 3 by norm_num,
      show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num, mul_zpow]
    simp only [zpow_neg, zpow_ofNat]; ring
  have h2 : j (q ^ 3 * z) (q ^ 3) = -z⁻¹ * j z (q ^ 3) := j_mul_q hq30 hq31 hz
  have h3 : j (q ^ 3 * z) q = -(q ^ 3)⁻¹ * (z ^ 3)⁻¹ * j z q := by
    rw [show q ^ 3 * z = q ^ (3 : ℤ) * z by rw [zpow_ofNat], j_shift_zpow hq0 hq1 hz 3]
    rw [show (3 : ℤ) * ((3 : ℤ) - 1) / 2 = 3 by norm_num,
      show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num,
      zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
    ring
  simp only [A, h1, h2, h3]
  have hq3ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hqne
  have hz3ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
  have halg : ∀ (J1 jxz jz3 jx jz : ℂ),
      J1 ^ 2 * (-(q ^ 3)⁻¹ * x ^ (-3 : ℤ) * (z ^ 3)⁻¹ * jxz) * (-z⁻¹ * jz3) /
          (jx * (-(q ^ 3)⁻¹ * (z ^ 3)⁻¹ * jz)) =
        -x ^ (-3 : ℤ) * z⁻¹ * (J1 ^ 2 * jxz * jz3 / (jx * jz)) := by
    intro J1 jxz jz3 jx jz
    by_cases hden : jx * jz = 0
    · have hden' : jx * (-(q ^ 3)⁻¹ * (z ^ 3)⁻¹ * jz) = 0 := by
        calc jx * (-(q ^ 3)⁻¹ * (z ^ 3)⁻¹ * jz) = -(q ^ 3)⁻¹ * (z ^ 3)⁻¹ * (jx * jz) := by ring
          _ = 0 := by rw [hden, mul_zero]
      rw [hden, hden', div_zero, div_zero, mul_zero]
    · have hjx : jx ≠ 0 := left_ne_zero_of_mul hden
      have hjz : jz ≠ 0 := right_ne_zero_of_mul hden
      field_simp [hq3ne, hz3ne, hjx, hjz]
  exact halg _ _ _ _ _

/-! ### Row 10.4.5: `g` as a constant term (`p9:thm:A-ct`, Hickerson Thm. 2.1) -/

/-- Cauchy product of two absolutely summable bilateral Laurent series on `‖z‖ = ρ`
computes the Laurent coefficients `laurentCoeff F m ρ = ∑' n : ℤ, a n * b (m - n)`. -/
lemma laurentCoeff_of_bilateral_mul {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {a b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ ‖a n‖ * ρ ^ n))
    (hb : Summable (fun s : ℤ ↦ ‖b s‖ * ρ ^ s))
    (hF : ∀ z : ℂ, ‖z‖ = ρ → F z = (∑' n : ℤ, a n * z ^ n) * (∑' s : ℤ, b s * z ^ s))
    (m : ℤ) :
    laurentCoeff F m ρ = ∑' n : ℤ, a n * b (m - n) := by
  let C : ℤ → ℂ := fun k ↦ ∑' n : ℤ, a n * b (k - n)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun p ↦ (p.2, p.1 - p.2)
      left_inv := fun ⟨n, s⟩ ↦ by ext <;> ring
      right_inv := fun ⟨k, n⟩ ↦ by ext <;> ring }
  have hprod_norm : Summable (fun p : ℤ × ℤ ↦ ‖a p.1 * b p.2‖ * ρ ^ (p.1 + p.2)) := by
    refine (ha.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun ⟨n, s⟩ ↦ ?_
    rw [norm_mul, zpow_add₀ hρ.ne']; ring
  have hreidx_norm : Summable (fun p : ℤ × ℤ ↦ ‖a p.2 * b (p.1 - p.2)‖ * ρ ^ p.1) := by
    refine (e.symm.summable_iff.mpr hprod_norm).congr fun ⟨k, n⟩ ↦ ?_
    simp only [Function.comp_def, e, Equiv.coe_fn_symm_mk]
    rw [add_sub_cancel]
  have hinner_norm : ∀ k : ℤ, Summable (fun n : ℤ ↦ ‖a n * b (k - n)‖) := by
    intro k
    have hk := (hreidx_norm.comp_injective (Prod.mk_right_injective k)).mul_right (ρ ^ (-k))
    refine hk.congr fun n ↦ ?_
    simp only [Function.comp_def, mul_assoc, ← zpow_add₀ hρ.ne', add_neg_cancel, zpow_zero, mul_one]
  have hC_summ : Summable (fun k : ℤ ↦ ‖C k‖ * ρ ^ k) := by
    have houter : Summable (fun k : ℤ ↦ ∑' n : ℤ, ‖a n * b (k - n)‖ * ρ ^ k) :=
      (hreidx_norm.hasSum.prod_fiberwise fun k ↦ ((hinner_norm k).mul_right (ρ ^ k)).hasSum).summable
    refine houter.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hinner_norm k)) (zpow_nonneg hρ.le k)
  have hsum_F : ∀ z : ℂ, ‖z‖ = ρ → HasSum (fun k : ℤ ↦ C k * z ^ k) (F z) := by
    intro z hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hρ)
    have ha_z : Summable (fun n : ℤ ↦ ‖a n * z ^ n‖) :=
      ha.congr fun n ↦ by rw [norm_mul, norm_zpow, hz]
    have hb_z : Summable (fun s : ℤ ↦ ‖b s * z ^ s‖) :=
      hb.congr fun s ↦ by rw [norm_mul, norm_zpow, hz]
    have hp_z_norm : Summable (fun p : ℤ × ℤ ↦ ‖(a p.1 * z ^ p.1) * (b p.2 * z ^ p.2)‖) :=
      (ha_z.mul_of_nonneg hb_z (fun n ↦ norm_nonneg (a n * z ^ n))
        (fun s ↦ norm_nonneg (b s * z ^ s))).congr
        fun p ↦ (norm_mul (a p.1 * z ^ p.1) (b p.2 * z ^ p.2)).symm
    have hp_z : Summable (fun p : ℤ × ℤ ↦ (a p.1 * z ^ p.1) * (b p.2 * z ^ p.2)) :=
      Summable.of_norm hp_z_norm
    have hp_reidx : Summable (fun p : ℤ × ℤ ↦ a p.2 * b (p.1 - p.2) * z ^ p.1) := by
      refine (e.symm.summable_iff.mpr hp_z).congr fun ⟨k, n⟩ ↦ ?_
      simp only [Function.comp_def, e, Equiv.coe_fn_symm_mk]
      have hzp : z ^ n * z ^ (k - n) = z ^ k := by rw [← zpow_add₀ hzne, add_sub_cancel]
      linear_combination (a n * b (k - n)) * hzp
    have hFz_eq : F z = ∑' p : ℤ × ℤ, a p.2 * b (p.1 - p.2) * z ^ p.1 := by
      rw [hF z hz]
      have hmul : (∑' n : ℤ, a n * z ^ n) * (∑' s : ℤ, b s * z ^ s) =
          ∑' p : ℤ × ℤ, (a p.1 * z ^ p.1) * (b p.2 * z ^ p.2) := by
        rw [hp_z.tsum_prod' (fun n ↦ (Summable.of_norm hb_z).mul_left (a n * z ^ n))]
        simp_rw [tsum_mul_left, tsum_mul_right]
      rw [hmul, ← e.symm.tsum_eq]
      refine tsum_congr fun ⟨k, n⟩ ↦ ?_
      simp only [e, Equiv.coe_fn_symm_mk]
      have hzp : z ^ n * z ^ (k - n) = z ^ k := by rw [← zpow_add₀ hzne, add_sub_cancel]
      linear_combination (a n * b (k - n)) * hzp
    have hC_z : Summable (fun k : ℤ ↦ C k * z ^ k) :=
      Summable.of_norm (hC_summ.congr fun k ↦ by rw [norm_mul, norm_zpow, hz])
    have htsum_eq : (∑' k : ℤ, C k * z ^ k) = F z := by
      rw [hFz_eq, hp_reidx.tsum_prod' (fun k ↦ (Summable.of_norm (hinner_norm k)).mul_right (z ^ k))]
      refine tsum_congr fun k ↦ ?_
      simp only [C, tsum_mul_right]
    rw [← htsum_eq]
    exact hC_z.hasSum
  exact (laurentCoeff_unique_of_hasSum hρ hC_summ hsum_F m).symm

/-- **Theorem 10.4.5** (`p9:thm:A-ct`, Hickerson Thm. 2.1).
For `0 < ‖q‖ < 1`, `x ≠ 0`, `x ∉ q^ℤ`:
1. `z ↦ A z x q` is holomorphic on the annulus `‖q‖ < ‖z‖ < 1`.
2. For every `ρ ∈ (‖q‖, 1)`, the `z^0` Laurent coefficient of `z ↦ A z x q` is `g x q`. -/
theorem g_constant_term {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hxnot : ∀ k : ℤ, x ≠ q ^ k) :
    DifferentiableOn ℂ (fun z : ℂ ↦ A z x q) (annulus ‖q‖ 1) ∧
    ∀ {ρ : ℝ}, ‖q‖ < ρ → ρ < 1 → laurentCoeff (fun z : ℂ ↦ A z x q) 0 ρ = g x q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hjx_ne : j x q ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hx0).mp h0
    exact hxnot k hk
  constructor
  · intro z hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hz.1)
    have hopen : IsOpen {(0 : ℂ)}ᶜ := isOpen_compl_singleton
    have hd_jxz : DifferentiableAt ℂ (fun w ↦ j (x * w) q) z := by
      have hd := (differentiableOn_j_mul_pow hq0 hq1 hx0 1).differentiableAt (hopen.mem_nhds hzne)
      simpa only [pow_one] using hd
    have hd_jz3 : DifferentiableAt ℂ (fun w ↦ j w (q ^ 3)) z :=
      (j_zeros hq30 hq31).1.differentiableAt (hopen.mem_nhds hzne)
    have hd_jz : DifferentiableAt ℂ (fun w ↦ j w q) z :=
      (j_zeros hq0 hq1).1.differentiableAt (hopen.mem_nhds hzne)
    have hjz_ne : j z q ≠ 0 := j_ne_zero_of_norm_between hq0 hq1 hz.1 hz.2
    have hnum : DifferentiableAt ℂ (fun w ↦ Jprod 1 q ^ 2 * j (x * w) q * j w (q ^ 3)) z :=
      ((differentiableAt_const _).mul hd_jxz).mul hd_jz3
    have hden : DifferentiableAt ℂ (fun w ↦ j x q * j w q) z :=
      (differentiableAt_const _).mul hd_jz
    exact (hnum.div hden (mul_ne_zero hjx_ne hjz_ne)).differentiableWithinAt
  · intro ρ hρq hρ1
    have hρ0 : 0 < ρ := lt_trans hq0 hρq
    have hρc_norm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hρc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    let a : ℤ → ℂ := fun n ↦ 1 / (1 - q ^ n * x)
    let b : ℤ → ℂ := fun s ↦ (-1 : ℂ) ^ s * (q ^ 3) ^ (s * (s - 1) / 2)
    have ha : Summable (fun n : ℤ ↦ ‖a n‖ * ρ ^ n) := by
      have hk := (kronecker_bilateral hq0 hq1 (hρc_norm.symm ▸ hρq) (hρc_norm.symm ▸ hρ1)
        hx0 hxnot).1
      refine hk.congr fun n ↦ ?_
      dsimp only [a]
      rw [norm_div, norm_div, norm_one, norm_zpow, hρc_norm, one_div_mul_eq_div]
    have hb : Summable (fun s : ℤ ↦ ‖b s‖ * ρ ^ s) := by
      have hj := summable_norm_j_jtp hq30 hq31 hρc_ne
      refine hj.congr fun s ↦ ?_
      dsimp only [b]
      rw [norm_mul, norm_zpow, hρc_norm]
    have hF : ∀ z : ℂ, ‖z‖ = ρ →
        Jprod 1 q * A z x q = (∑' n : ℤ, a n * z ^ n) * (∑' s : ℤ, b s * z ^ s) := by
      intro z hz
      have hzne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hρ0)
      have hk := (kronecker_bilateral hq0 hq1 (hz.symm ▸ hρq) (hz.symm ▸ hρ1) hx0 hxnot).2
      have hj3 := j_jtp hq30 hq31 hzne
      have hsum1 : (∑' n : ℤ, a n * z ^ n) = Jprod 1 q ^ 3 * j (z * x) q / (j z q * j x q) := by
        rw [← hk]
        refine tsum_congr fun n ↦ ?_
        dsimp only [a]; ring
      have hsum2 : (∑' s : ℤ, b s * z ^ s) = j z (q ^ 3) := hj3.symm
      rw [hsum1, hsum2, A, mul_comm z x, mul_comm (j z q) (j x q)]
      ring
    have hc0 := laurentCoeff_of_bilateral_mul hρ0 ha hb hF 0
    rw [laurentCoeff_const_mul] at hc0
    have hsum_eq : (∑' n : ℤ, a n * b (0 - n)) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n) := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [a, b]
      rw [zero_sub]
      have hsign : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
        rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
      have hpow : (q ^ 3) ^ ((-n) * (-n - 1) / 2) = q ^ (3 * n * (n + 1) / 2) := by
        have hdvd : (2 : ℤ) ∣ n * (n + 1) := by
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k + 1), by ring⟩
          · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        have he1 : (-n) * (-n - 1) = n * (n + 1) := by ring
        have he2 : 3 * (n * (n + 1) / 2) = 3 * n * (n + 1) / 2 := by
          have h1 := Int.mul_ediv_cancel' hdvd
          have h2 : 3 * n * (n + 1) = 2 * (3 * (n * (n + 1) / 2)) := by linarith
          rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
        rw [he1, ← zpow_natCast q 3, ← zpow_mul, Nat.cast_ofNat, he2]
      rw [hsign, hpow, mul_comm (q ^ n) x]; ring
    rw [hsum_eq, ← g_eq_lambert hq0 hq1 hx0 hxnot] at hc0
    exact mul_left_cancel₀ hJ1_ne hc0

/-! ### Reusable analytic continuation & Gaussian Lambert helpers for `10.4.6`, `10.5.5`, `10.6.4` -/

/-- Additivity of `laurentCoeff` for functions continuous on the circle `‖z‖ = ρ`. -/
lemma laurentCoeff_add {F G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.sphere (0 : ℂ) ρ))
    (hG : ContinuousOn G (Metric.sphere (0 : ℂ) ρ)) (m : ℤ) :
    laurentCoeff (fun z ↦ F z + G z) m ρ = laurentCoeff F m ρ + laurentCoeff G m ρ := by
  have hint : ∀ {H : ℂ → ℂ}, ContinuousOn H (Metric.sphere (0 : ℂ) ρ) →
      IntervalIntegrable (fun θ : ℝ ↦ H ((ρ : ℂ) * cexp (θ * I)) * cexp (-I * m * θ))
        MeasureTheory.volume 0 (2 * Real.pi) := by
    intro H hH
    have hc1 : Continuous (fun θ : ℝ ↦ H ((ρ : ℂ) * cexp (θ * I))) :=
      hH.comp_continuous (continuous_const.mul ((continuous_ofReal.mul continuous_const).cexp))
        fun θ ↦ by
          simp only [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hc2 : Continuous (fun θ : ℝ ↦ cexp (-I * m * θ)) :=
      (continuous_const.mul continuous_ofReal).cexp
    exact (hc1.mul hc2).intervalIntegrable _ _
  unfold laurentCoeff
  have hrew : (fun θ : ℝ ↦ (F ((ρ : ℂ) * cexp (θ * I)) + G ((ρ : ℂ) * cexp (θ * I))) *
        cexp (-I * m * θ)) =
      fun θ : ℝ ↦ F ((ρ : ℂ) * cexp (θ * I)) * cexp (-I * m * θ) +
        G ((ρ : ℂ) * cexp (θ * I)) * cexp (-I * m * θ) := funext fun _ ↦ by ring
  rw [hrew, intervalIntegral.integral_add (hint hF) (hint hG), mul_add]

/-- Subtractivity of `laurentCoeff` for functions continuous on the circle `‖z‖ = ρ`. -/
lemma laurentCoeff_sub {F G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.sphere (0 : ℂ) ρ))
    (hG : ContinuousOn G (Metric.sphere (0 : ℂ) ρ)) (m : ℤ) :
    laurentCoeff (fun z ↦ F z - G z) m ρ = laurentCoeff F m ρ - laurentCoeff G m ρ := by
  have hneg : laurentCoeff (fun z ↦ -G z) m ρ = -laurentCoeff G m ρ := by
    simpa only [neg_one_mul] using laurentCoeff_const_mul (-1 : ℂ) G m ρ
  have hGneg : ContinuousOn (fun z ↦ -G z) (Metric.sphere (0 : ℂ) ρ) := hG.neg
  have hadd := laurentCoeff_add hρ hF hGneg m
  simp only [sub_eq_add_neg]
  rw [hadd, hneg]

/-- Radius-inverting rule for `laurentCoeff`: `c_m(z ↦ G z⁻¹, ρ) = c_{-m}(G, ρ⁻¹)`. -/
lemma laurentCoeff_comp_inv_radius (G : ℂ → ℂ) (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    laurentCoeff (fun z ↦ G z⁻¹) m ρ = laurentCoeff G (-m) ρ⁻¹ := by
  unfold laurentCoeff
  have hinv_pow : ((ρ⁻¹ : ℝ) : ℂ) ^ (- -m) = (ρ : ℂ) ^ (-m) := by
    rw [neg_neg, Complex.ofReal_inv, inv_zpow, zpow_neg]
  rw [hinv_pow]
  refine congrArg (((ρ : ℂ) ^ (-m) / (2 * (Real.pi : ℂ))) * ·) ?_
  have hper : Function.Periodic
      (fun θ : ℝ ↦ G ((ρ⁻¹ : ℂ) * cexp (θ * I)) * cexp (-I * (-m : ℤ) * θ)) (2 * Real.pi) := by
    intro θ
    have h1 : cexp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = cexp (θ * I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = θ * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : cexp (-I * (-m : ℤ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        cexp (-I * (-m : ℤ) * θ) := by
      rw [show -I * (-m : ℤ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          -I * (-m : ℤ) * θ + (m : ℤ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    dsimp only
    rw [h1, h2]
  have hrew : (fun θ : ℝ ↦ G (((ρ : ℂ) * cexp (θ * I))⁻¹) * cexp (-I * m * θ)) =
      fun θ : ℝ ↦ G ((ρ⁻¹ : ℂ) * cexp ((-θ : ℝ) * I)) * cexp (-I * (-m : ℤ) * (-θ : ℝ)) := by
    funext θ
    rw [mul_inv, ← Complex.exp_neg,
      show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      show -I * (m : ℂ) * θ = -I * ((-m : ℤ) : ℂ) * ((-θ : ℝ) : ℂ) by push_cast; ring]
  rw [hrew, intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ ↦ G ((ρ⁻¹ : ℂ) * cexp (θ * I)) * cexp (-I * (-m : ℤ) * θ))
    (a := (0 : ℝ)) (b := 2 * Real.pi), neg_zero]
  have hshift := hper.intervalIntegral_add_eq (-2 * Real.pi) 0
  have hsimp : (-2 * Real.pi : ℝ) + 2 * Real.pi = 0 := by ring
  have hsimp2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [hsimp, hsimp2] at hshift
  rw [← neg_mul]
  simpa only [Complex.ofReal_inv] using hshift

/-- Removable singularity extension on `ℂˣ` for a function holomorphic off a discrete closed set `P`
whose simple-pole residue vanishes at every point of `P`. -/
lemma removable_extension_of_poles {P : Set ℂ} {F_raw : ℂ → ℂ}
    (hP_disc : ∀ z₀ ∈ P, z₀ ≠ 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, z ≠ 0 ∧ (z ∈ P → z = z₀))
    (hP_closed : ∀ z₀ : ℂ, z₀ ≠ 0 → z₀ ∉ P → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, z ≠ 0 ∧ z ∉ P)
    (hdiff : DifferentiableOn ℂ F_raw ({(0 : ℂ)}ᶜ \ P))
    (hres : ∀ z₀ ∈ P, z₀ ≠ 0 → Tendsto (fun z : ℂ ↦ (z - z₀) * F_raw z) (𝓝[≠] z₀) (nhds 0)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {(0 : ℂ)}ᶜ ∧ (∀ z : ℂ, z ≠ 0 → z ∉ P → F z = F_raw z) := by
  classical
  let F : ℂ → ℂ := fun z ↦ if z ∈ P then limUnder (𝓝[≠] z) F_raw else F_raw z
  refine ⟨F, ?_, fun z _ hzP ↦ by simp only [F, hzP, ↓reduceIte]⟩
  intro z₀ hz₀
  have hz₀_ne : z₀ ≠ 0 := Set.mem_compl_singleton_iff.mp hz₀
  by_cases hz₀P : z₀ ∈ P
  · obtain ⟨ε, hε, hball⟩ := hP_disc z₀ hz₀P hz₀_ne
    have hdiff_punct : DifferentiableOn ℂ F_raw (Metric.ball z₀ ε \ {z₀}) := by
      refine hdiff.mono fun z hz ↦ ?_
      have hb := hball z hz.1
      refine ⟨hb.1, fun hzP ↦ hz.2 (hb.2 hzP)⟩
    have hlittleO : (fun z : ℂ ↦ F_raw z - F_raw z₀) =o[𝓝[≠] z₀] fun z : ℂ ↦ (z - z₀)⁻¹ := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have h0 : Tendsto (fun z : ℂ ↦ (z - z₀) * F_raw z₀) (𝓝[≠] z₀) (nhds 0) := by
          have hz : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (nhds 0) := by
            have h1 : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (nhds (z₀ - z₀)) :=
              tendsto_id.sub tendsto_const_nhds
            rw [sub_self] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          simpa only [zero_mul] using hz.mul_const (F_raw z₀)
        have hsub := (hres z₀ hz₀P hz₀_ne).sub h0
        rw [sub_self] at hsub
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z _
        rw [div_inv_eq_mul]; ring
      · filter_upwards [self_mem_nhdsWithin] with z hz hinv
        exact (inv_ne_zero (sub_ne_zero.mpr hz) hinv).elim
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) hdiff_punct hlittleO
    have heq_ball : Set.EqOn F (Function.update F_raw z₀ (limUnder (𝓝[≠] z₀) F_raw))
        (Metric.ball z₀ ε) := by
      intro z hz
      by_cases hzz : z = z₀
      · subst hzz; simp only [F, hz₀P, ↓reduceIte, Function.update_self]
      · have hzP : z ∉ P := fun h ↦ hzz ((hball z hz).2 h)
        simp only [F, hzP, ↓reduceIte, Function.update_of_ne hzz]
    have hF_ball : DifferentiableOn ℂ F (Metric.ball z₀ ε) := hupd.congr heq_ball
    exact (hF_ball.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hε))).differentiableWithinAt
  · obtain ⟨ε, hε, hball⟩ := hP_closed z₀ hz₀_ne hz₀P
    have hdiff_ball : DifferentiableOn ℂ F_raw (Metric.ball z₀ ε) :=
      hdiff.mono fun z hz ↦ ⟨(hball z hz).1, (hball z hz).2⟩
    have heq_ball : Set.EqOn F F_raw (Metric.ball z₀ ε) := fun z hz ↦ by
      simp only [F, (hball z hz).2, ↓reduceIte]
    exact ((hdiff_ball.congr heq_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).differentiableWithinAt

/-- Propagating `(z - z₀) * F_raw z → 0` under a quasi-periodic shift `F_raw (p * z) = C * z^(-n) * F_raw z`. -/
lemma tendsto_mul_zero_of_fe_shift {P : Set ℂ} {F_raw : ℂ → ℂ} {p C : ℂ} {n : ℤ}
    (hp : p ≠ 0) (hC : C ≠ 0)
    (hP_disc : ∀ z₀ : ℂ, z₀ ≠ 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, z ≠ 0 ∧ (z ∈ P → z = z₀))
    (hfe : ∀ z : ℂ, z ≠ 0 → z ∉ P → p * z ∉ P → F_raw (p * z) = C * z ^ (-n) * F_raw z)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (h0 : Tendsto (fun z : ℂ ↦ (z - z₀) * F_raw z) (𝓝[≠] z₀) (nhds 0)) (k : ℤ) :
    Tendsto (fun z : ℂ ↦ (z - p ^ k * z₀) * F_raw z) (𝓝[≠] (p ^ k * z₀)) (nhds 0) := by
  have hstep_fwd : ∀ {w₀ : ℂ}, w₀ ≠ 0 →
      Tendsto (fun z : ℂ ↦ (z - w₀) * F_raw z) (𝓝[≠] w₀) (nhds 0) →
      Tendsto (fun z : ℂ ↦ (z - p * w₀) * F_raw z) (𝓝[≠] (p * w₀)) (nhds 0) := by
    intro w₀ hw₀ h
    have hmap : Tendsto (fun z : ℂ ↦ p⁻¹ * z) (𝓝[≠] (p * w₀)) (𝓝[≠] w₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun z : ℂ ↦ p⁻¹ * z) (𝓝 (p * w₀)) (nhds (p⁻¹ * (p * w₀))) :=
          tendsto_const_nhds.mul tendsto_id
        rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz heq
        exact hz (by calc z = p * (p⁻¹ * z) := by rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
          _ = p * w₀ := by rw [heq])
    have h1 : Tendsto (fun z : ℂ ↦ (p⁻¹ * z - w₀) * F_raw (p⁻¹ * z)) (𝓝[≠] (p * w₀)) (nhds 0) :=
      h.comp hmap
    have h2 : Tendsto (fun z : ℂ ↦ p * C * (p⁻¹ * z) ^ (-n)) (𝓝[≠] (p * w₀))
        (nhds (p * C * w₀ ^ (-n))) := by
      have hc : ContinuousAt (fun z : ℂ ↦ p * C * (p⁻¹ * z) ^ (-n)) (p * w₀) := by
        refine continuousAt_const.mul (ContinuousAt.zpow₀ (continuousAt_const.mul continuousAt_id)
          (-n) (Or.inl ?_))
        change p⁻¹ * (p * w₀) ≠ 0
        rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]; exact hw₀
      simpa only [← mul_assoc, inv_mul_cancel₀ hp, one_mul] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun z : ℂ ↦ (p * C * (p⁻¹ * z) ^ (-n)) *
        ((p⁻¹ * z - w₀) * F_raw (p⁻¹ * z))) (𝓝[≠] (p * w₀)) (nhds 0) := by
      simpa only [mul_zero] using h2.mul h1
    obtain ⟨ε1, hε1, hb1⟩ := hP_disc (p * w₀) (mul_ne_zero hp hw₀)
    obtain ⟨ε2, hε2, hb2⟩ := hP_disc w₀ hw₀
    have hev1 : ∀ᶠ z in 𝓝[≠] (p * w₀), z ∈ Metric.ball (p * w₀) ε1 ∧ z ≠ p * w₀ :=
      Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε1)) self_mem_nhdsWithin
    have hev2 : ∀ᶠ z in 𝓝[≠] (p * w₀), p⁻¹ * z ∈ Metric.ball w₀ ε2 ∧ p⁻¹ * z ≠ w₀ :=
      hmap.eventually (Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε2)) self_mem_nhdsWithin)
    refine hprod.congr' ?_
    filter_upwards [hev1, hev2] with z hz1 hz2
    have hzp : z ∉ P := fun h ↦ hz1.2 ((hb1 z hz1.1).2 h)
    have hizp : p⁻¹ * z ∉ P := fun h ↦ hz2.2 ((hb2 _ hz2.1).2 h)
    have hiz0 : p⁻¹ * z ≠ 0 := (hb2 _ hz2.1).1
    have hfe' := hfe (p⁻¹ * z) hiz0 hizp (by rwa [← mul_assoc, mul_inv_cancel₀ hp, one_mul])
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul] at hfe'
    rw [hfe']
    have hsub : p * (p⁻¹ * z - w₀) = z - p * w₀ := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    linear_combination (C * (p⁻¹ * z) ^ (-n) * F_raw (p⁻¹ * z)) * hsub
  have hstep_bwd : ∀ {w₀ : ℂ}, w₀ ≠ 0 →
      Tendsto (fun z : ℂ ↦ (z - w₀) * F_raw z) (𝓝[≠] w₀) (nhds 0) →
      Tendsto (fun z : ℂ ↦ (z - p⁻¹ * w₀) * F_raw z) (𝓝[≠] (p⁻¹ * w₀)) (nhds 0) := by
    intro w₀ hw₀ h
    have hmap : Tendsto (fun z : ℂ ↦ p * z) (𝓝[≠] (p⁻¹ * w₀)) (𝓝[≠] w₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun z : ℂ ↦ p * z) (𝓝 (p⁻¹ * w₀)) (nhds (p * (p⁻¹ * w₀))) :=
          tendsto_const_nhds.mul tendsto_id
        rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz heq
        exact hz (by calc z = p⁻¹ * (p * z) := by rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
          _ = p⁻¹ * w₀ := by rw [heq])
    have h1 : Tendsto (fun z : ℂ ↦ (p * z - w₀) * F_raw (p * z)) (𝓝[≠] (p⁻¹ * w₀)) (nhds 0) :=
      h.comp hmap
    have h2 : Tendsto (fun z : ℂ ↦ p⁻¹ * C⁻¹ * z ^ n) (𝓝[≠] (p⁻¹ * w₀))
        (nhds (p⁻¹ * C⁻¹ * (p⁻¹ * w₀) ^ n)) := by
      have hc : ContinuousAt (fun z : ℂ ↦ p⁻¹ * C⁻¹ * z ^ n) (p⁻¹ * w₀) :=
        continuousAt_const.mul (ContinuousAt.zpow₀ continuousAt_id n
          (Or.inl (mul_ne_zero (inv_ne_zero hp) hw₀)))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun z : ℂ ↦ (p⁻¹ * C⁻¹ * z ^ n) *
        ((p * z - w₀) * F_raw (p * z))) (𝓝[≠] (p⁻¹ * w₀)) (nhds 0) := by
      simpa only [mul_zero] using h2.mul h1
    obtain ⟨ε1, hε1, hb1⟩ := hP_disc (p⁻¹ * w₀) (mul_ne_zero (inv_ne_zero hp) hw₀)
    obtain ⟨ε2, hε2, hb2⟩ := hP_disc w₀ hw₀
    have hev1 : ∀ᶠ z in 𝓝[≠] (p⁻¹ * w₀), z ∈ Metric.ball (p⁻¹ * w₀) ε1 ∧ z ≠ p⁻¹ * w₀ :=
      Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε1)) self_mem_nhdsWithin
    have hev2 : ∀ᶠ z in 𝓝[≠] (p⁻¹ * w₀), p * z ∈ Metric.ball w₀ ε2 ∧ p * z ≠ w₀ :=
      hmap.eventually (Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε2)) self_mem_nhdsWithin)
    refine hprod.congr' ?_
    filter_upwards [hev1, hev2] with z hz1 hz2
    have hzp : z ∉ P := fun h ↦ hz1.2 ((hb1 z hz1.1).2 h)
    have hpzp : p * z ∉ P := fun h ↦ hz2.2 ((hb2 _ hz2.1).2 h)
    have hz_ne : z ≠ 0 := (hb1 z hz1.1).1
    have hfe' := hfe z hz_ne hzp hpzp
    rw [hfe']
    have hinv_z : z ^ n * z ^ (-n) = 1 := by rw [← zpow_add₀ hz_ne, add_neg_cancel, zpow_zero]
    have hsub : p⁻¹ * (p * z - w₀) = z - p⁻¹ * w₀ := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    calc p⁻¹ * C⁻¹ * z ^ n * ((p * z - w₀) * (C * z ^ (-n) * F_raw z))
        = (C⁻¹ * C) * (z ^ n * z ^ (-n)) * (p⁻¹ * (p * z - w₀)) * F_raw z := by ring
      _ = (z - p⁻¹ * w₀) * F_raw z := by rw [inv_mul_cancel₀ hC, hinv_z, hsub, one_mul, one_mul]
  induction k using Int.induction_on with
  | zero => simpa only [zpow_zero, one_mul] using h0
  | succ k ih =>
    have hrew : p ^ ((k : ℤ) + 1) * z₀ = p * (p ^ (k : ℤ) * z₀) := by
      rw [zpow_add_one₀ hp]; ring
    rw [hrew]
    exact hstep_fwd (mul_ne_zero (zpow_ne_zero _ hp) hz₀) ih
  | pred k ih =>
    have hrew : p ^ (-(k : ℤ) - 1) * z₀ = p⁻¹ * (p ^ (-(k : ℤ)) * z₀) := by
      rw [zpow_sub_one₀ hp]; ring
    rw [hrew]
    exact hstep_bwd (mul_ne_zero (zpow_ne_zero _ hp) hz₀) ih

/-- Extending a shift functional equation from `ℂˣ \ P` to all of `ℂˣ` by continuity. -/
lemma fe_shift_of_dense {P : Set ℂ} {F F_raw : ℂ → ℂ} {p C : ℂ} {n : ℤ}
    (hp : p ≠ 0)
    (hP_disc : ∀ z₀ : ℂ, z₀ ≠ 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, z ≠ 0 ∧ (z ∈ P → z = z₀))
    (hF : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ)
    (hF_eq : ∀ z : ℂ, z ≠ 0 → z ∉ P → F z = F_raw z)
    (hfe : ∀ z : ℂ, z ≠ 0 → z ∉ P → p * z ∉ P → F_raw (p * z) = C * z ^ (-n) * F_raw z) :
    ∀ z : ℂ, z ≠ 0 → F (p * z) = C * z ^ (-n) * F z := by
  intro z₀ hz₀
  have hL : ContinuousAt (fun z ↦ F (p * z)) z₀ := by
    have h1 := (hF.differentiableAt (isOpen_compl_singleton.mem_nhds (mul_ne_zero hp hz₀))).continuousAt
    exact h1.comp (continuousAt_const.mul continuousAt_id)
  have hR : ContinuousAt (fun z ↦ C * z ^ (-n) * F z) z₀ := by
    have h1 := (hF.differentiableAt (isOpen_compl_singleton.mem_nhds hz₀)).continuousAt
    exact (continuousAt_const.mul (ContinuousAt.zpow₀ continuousAt_id (-n) (Or.inl hz₀))).mul h1
  obtain ⟨ε1, hε1, hb1⟩ := hP_disc z₀ hz₀
  obtain ⟨ε2, hε2, hb2⟩ := hP_disc (p * z₀) (mul_ne_zero hp hz₀)
  have hmap : Tendsto (fun z : ℂ ↦ p * z) (𝓝[≠] z₀) (𝓝[≠] (p * z₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz heq
    exact hz (mul_left_cancel₀ hp heq)
  have hev1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε1 ∧ z ≠ z₀ :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε1)) self_mem_nhdsWithin
  have hev2 : ∀ᶠ z in 𝓝[≠] z₀, p * z ∈ Metric.ball (p * z₀) ε2 ∧ p * z ≠ p * z₀ :=
    hmap.eventually (Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε2)) self_mem_nhdsWithin)
  have heq : (fun z ↦ F (p * z)) =ᶠ[𝓝[≠] z₀] fun z ↦ C * z ^ (-n) * F z := by
    filter_upwards [hev1, hev2] with z hz1 hz2
    have hzp : z ∉ P := fun h ↦ hz1.2 ((hb1 z hz1.1).2 h)
    have hpzp : p * z ∉ P := fun h ↦ hz2.2 ((hb2 _ hz2.1).2 h)
    have hz_ne : z ≠ 0 := (hb1 z hz1.1).1
    rw [hF_eq (p * z) (mul_ne_zero hp hz_ne) hpzp, hF_eq z hz_ne hzp, hfe z hz_ne hzp hpzp]
  exact tendsto_nhds_unique ((hL.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (hR.tendsto.mono_left nhdsWithin_le_nhds)

/-- Extending an inversion functional equation from `ℂˣ \ P` to all of `ℂˣ` by continuity. -/
lemma fe_inv_of_dense {P : Set ℂ} {F F_raw : ℂ → ℂ} {C : ℂ} {n : ℤ}
    (hP_disc : ∀ z₀ : ℂ, z₀ ≠ 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, z ≠ 0 ∧ (z ∈ P → z = z₀))
    (hF : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ)
    (hF_eq : ∀ z : ℂ, z ≠ 0 → z ∉ P → F z = F_raw z)
    (hfe : ∀ z : ℂ, z ≠ 0 → z ∉ P → z⁻¹ ∉ P → F_raw z⁻¹ = C * z ^ (-n) * F_raw z) :
    ∀ z : ℂ, z ≠ 0 → F z⁻¹ = C * z ^ (-n) * F z := by
  intro z₀ hz₀
  have hL : ContinuousAt (fun z ↦ F z⁻¹) z₀ := by
    have h1 := (hF.differentiableAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hz₀))).continuousAt
    exact h1.comp (continuousAt_inv₀ hz₀)
  have hR : ContinuousAt (fun z ↦ C * z ^ (-n) * F z) z₀ := by
    have h1 := (hF.differentiableAt (isOpen_compl_singleton.mem_nhds hz₀)).continuousAt
    exact (continuousAt_const.mul (ContinuousAt.zpow₀ continuousAt_id (-n) (Or.inl hz₀))).mul h1
  obtain ⟨ε1, hε1, hb1⟩ := hP_disc z₀ hz₀
  obtain ⟨ε2, hε2, hb2⟩ := hP_disc z₀⁻¹ (inv_ne_zero hz₀)
  have hmap : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[≠] z₀) (𝓝[≠] z₀⁻¹) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousAt_inv₀ hz₀).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz heq
    exact hz (inv_injective heq)
  have hev1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε1 ∧ z ≠ z₀ :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε1)) self_mem_nhdsWithin
  have hev2 : ∀ᶠ z in 𝓝[≠] z₀, z⁻¹ ∈ Metric.ball z₀⁻¹ ε2 ∧ z⁻¹ ≠ z₀⁻¹ :=
    hmap.eventually (Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε2)) self_mem_nhdsWithin)
  have heq : (fun z ↦ F z⁻¹) =ᶠ[𝓝[≠] z₀] fun z ↦ C * z ^ (-n) * F z := by
    filter_upwards [hev1, hev2] with z hz1 hz2
    have hzp : z ∉ P := fun h ↦ hz1.2 ((hb1 z hz1.1).2 h)
    have hizp : z⁻¹ ∉ P := fun h ↦ hz2.2 ((hb2 _ hz2.1).2 h)
    have hz_ne : z ≠ 0 := (hb1 z hz1.1).1
    rw [hF_eq z⁻¹ (inv_ne_zero hz_ne) hizp, hF_eq z hz_ne hzp, hfe z hz_ne hzp hizp]
  exact tendsto_nhds_unique ((hL.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (hR.tendsto.mono_left nhdsWithin_le_nhds)

/-- Discreteness of `q^ℤ` in `ℂˣ` (also works for `{z : z^b ∈ q^(mℤ)}`). -/
lemma pow_mem_qpow_discrete {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {b m : ℕ}
    (hb : 1 ≤ b) (hm : 1 ≤ m) :
    let P : Set ℂ := {z : ℂ | ∃ k : ℤ, z ^ b = (q ^ m) ^ k}
    (∀ z₀ : ℂ, z₀ ≠ 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, z ≠ 0 ∧ (z ∈ P → z = z₀)) ∧
    (∀ z₀ : ℂ, z₀ ≠ 0 → z₀ ∉ P → ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, z ≠ 0 ∧ z ∉ P) := by
  intro P
  have hqm0 : 0 < ‖q ^ m‖ := by rw [norm_pow]; exact pow_pos hq0 m
  have hqm1 : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  -- `P` is the zero set of the nonzero holomorphic function `f(z) = j(z^b, q^m)` on `ℂˣ`
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ j (z ^ b) (q ^ m)) {(0 : ℂ)}ᶜ := by
    simpa only [one_mul] using differentiableOn_j_mul_pow hqm0 hqm1 one_ne_zero b
  have hf_zero : ∀ z : ℂ, z ≠ 0 → (j (z ^ b) (q ^ m) = 0 ↔ z ∈ P) := fun z hz ↦
    (j_zeros hqm0 hqm1).2.1 (pow_ne_zero b hz)
  have hf_not_id : ∀ z₀ : ℂ, z₀ ≠ 0 →
      ¬ (∀ᶠ z in 𝓝 z₀, j (z ^ b) (q ^ m) = 0) := by
    intro z₀ hz₀ hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    have hset_uncount : ¬ Set.Countable (Set.Ioo (0 : ℝ) (min (δ / ‖z₀‖) 1)) := by
      intro hct
      have h0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) (min (δ / ‖z₀‖) 1)) = 0 :=
        hct.measure_zero MeasureTheory.volume
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
      exact not_lt.mpr h0 (lt_min (div_pos hδ hnorm_pos) one_pos)
    have hsub : Set.Ioo (0 : ℝ) (min (δ / ‖z₀‖) 1) ⊆
        ⋃ k : ℤ, {t : ℝ | 0 < t ∧ ((1 + t) * ‖z₀‖) ^ b = ‖q ^ m‖ ^ k} := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < δ / ‖z₀‖ := lt_of_lt_of_le ht.2 (min_le_left _ _)
      set w : ℂ := ((1 + t : ℝ) : ℂ) * z₀
      have hw_dist : dist w z₀ < δ := by
        rw [dist_eq_norm, show w - z₀ = (t : ℂ) * z₀ by simp only [w]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact (lt_div_iff₀ hnorm_pos).mp ht1
      have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) hz₀
      have hj0 : j (w ^ b) (q ^ m) = 0 := hball hw_dist
      obtain ⟨k, hk⟩ := (hf_zero w hw0).mp hj0
      refine Set.mem_iUnion.mpr ⟨k, ht0, ?_⟩
      have hnorm := congrArg norm hk
      simpa only [w, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t), norm_zpow] using hnorm
    have hcount : Set.Countable
        (⋃ k : ℤ, {t : ℝ | 0 < t ∧ ((1 + t) * ‖z₀‖) ^ b = ‖q ^ m‖ ^ k}) := by
      refine Set.countable_iUnion fun k ↦ Set.Subsingleton.countable fun t₁ ht₁ t₂ ht₂ ↦ ?_
      have heq : ((1 + t₁) * ‖z₀‖) ^ b = ((1 + t₂) * ‖z₀‖) ^ b := ht₁.2.trans ht₂.2.symm
      have h1 : (1 + t₁) * ‖z₀‖ = (1 + t₂) * ‖z₀‖ := by
        by_contra hne
        have ht1_nn : 0 ≤ (1 + t₁) * ‖z₀‖ := mul_nonneg (by linarith [ht₁.1]) hnorm_pos.le
        have ht2_nn : 0 ≤ (1 + t₂) * ‖z₀‖ := mul_nonneg (by linarith [ht₂.1]) hnorm_pos.le
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pow_lt_pow_left₀ hlt ht1_nn (by omega : b ≠ 0); linarith
        · have := pow_lt_pow_left₀ hgt ht2_nn (by omega : b ≠ 0); linarith
      have h2 := mul_right_cancel₀ hnorm_pos.ne' h1
      linarith
    exact hset_uncount (hcount.mono hsub)
  refine ⟨fun z₀ hz₀ ↦ ?_, fun z₀ hz₀ hz₀P ↦ ?_⟩
  · have han : AnalyticAt ℂ (fun z : ℂ ↦ j (z ^ b) (q ^ m)) z₀ :=
      (hf_diff.analyticOnNhd isOpen_compl_singleton) z₀ hz₀
    have hev_ne : ∀ᶠ z in 𝓝[≠] z₀, j (z ^ b) (q ^ m) ≠ 0 :=
      han.eventually_eq_zero_or_eventually_ne_zero.resolve_left (hf_not_id z₀ hz₀)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
    obtain ⟨δ, hδ, hball⟩ := hev_ne
    refine ⟨min δ ‖z₀‖, lt_min hδ (norm_pos_iff.mpr hz₀), fun z hz ↦ ?_⟩
    have hzne : z ≠ 0 := by
      intro h0; subst h0
      have hd : ‖z₀‖ < min δ ‖z₀‖ := by simpa [Metric.mem_ball, dist_zero_left] using hz
      linarith [min_le_right δ ‖z₀‖]
    refine ⟨hzne, fun hzP ↦ ?_⟩
    by_contra hne
    have hlt : dist z z₀ < δ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
    exact hball hlt hne ((hf_zero z hzne).mpr hzP)
  · have hjne : j (z₀ ^ b) (q ^ m) ≠ 0 := fun h0 ↦ hz₀P ((hf_zero z₀ hz₀).mp h0)
    have hcont : ContinuousAt (fun z : ℂ ↦ j (z ^ b) (q ^ m)) z₀ :=
      (hf_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hz₀)).continuousAt
    have hev : ∀ᶠ z in 𝓝 z₀, j (z ^ b) (q ^ m) ≠ 0 := hcont.eventually_ne hjne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ ‖z₀‖, lt_min hδ (norm_pos_iff.mpr hz₀), fun z hz ↦ ?_⟩
    have hzne : z ≠ 0 := by
      intro h0; subst h0
      have hd : ‖z₀‖ < min δ ‖z₀‖ := by simpa [Metric.mem_ball, dist_zero_left] using hz
      linarith [min_le_right δ ‖z₀‖]
    refine ⟨hzne, fun hzP ↦ hball (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
      ((hf_zero z hzne).mpr hzP)⟩

/-- Gaussian decay criterion from `summable_norm_j_jtp`: if `α ≥ 1`, `‖q‖ < 1`, then for any
`β : ℤ` and `R > 0`, `∑_{r : ℤ} ‖q‖^(α * (r * (r - 1) / 2) + β * r) * R ^ r.natAbs` converges. -/
lemma summable_gaussian_int {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {α : ℕ} (hα : 1 ≤ α)
    (β : ℤ) {R : ℝ} (hR : 0 < R) :
    Summable (fun r : ℤ ↦ ‖q‖ ^ ((α : ℤ) * (r * (r - 1) / 2) + β * r) * R ^ r.natAbs) := by
  have hqa0 : 0 < ‖q ^ α‖ := by rw [norm_pow]; exact pow_pos hq0 α
  have hqa1 : ‖q ^ α‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hx1_pos : 0 < ‖q‖ ^ β * R := mul_pos (zpow_pos hq0 β) hR
  have hx2_pos : 0 < ‖q‖ ^ β / R := div_pos (zpow_pos hq0 β) hR
  have hs1 := summable_norm_j_jtp hqa0 hqa1 (x := ((‖q‖ ^ β * R : ℝ) : ℂ))
    (Complex.ofReal_ne_zero.mpr hx1_pos.ne')
  have hs2 := summable_norm_j_jtp hqa0 hqa1 (x := ((‖q‖ ^ β / R : ℝ) : ℂ))
    (Complex.ofReal_ne_zero.mpr hx2_pos.ne')
  have hrew : ∀ (x : ℝ), 0 < x → ∀ r : ℤ,
      ‖(-1 : ℂ) ^ r * (q ^ α) ^ (r * (r - 1) / 2) * ((x : ℂ) ^ r)‖ =
        ‖q‖ ^ ((α : ℤ) * (r * (r - 1) / 2)) * x ^ r := fun x hx r ↦ by
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, norm_pow,
      ← zpow_natCast ‖q‖ α, ← zpow_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hs1' : Summable (fun r : ℤ ↦ ‖q‖ ^ ((α : ℤ) * (r * (r - 1) / 2)) * (‖q‖ ^ β * R) ^ r) :=
    hs1.congr (hrew _ hx1_pos)
  have hs2' : Summable (fun r : ℤ ↦ ‖q‖ ^ ((α : ℤ) * (r * (r - 1) / 2)) * (‖q‖ ^ β / R) ^ r) :=
    hs2.congr (hrew _ hx2_pos)
  refine (hs1'.add hs2').of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hnat : (r.natAbs : ℤ) = r := by omega
    rw [zpow_add₀ hq0.ne', mul_zpow, ← zpow_natCast R r.natAbs, hnat, ← zpow_mul ‖q‖ β r]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hnat : (r.natAbs : ℤ) = -r := by omega
    rw [zpow_add₀ hq0.ne', div_zpow, ← zpow_natCast R r.natAbs, hnat, zpow_neg,
      ← zpow_mul ‖q‖ β r, div_eq_mul_inv]
    exact le_of_eq (by ring)

/-- Holomorphy and single-term splitting of a Gaussian-decay Lambert series. -/
lemma gaussian_lambert_diff {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) (a d e : ℤ) {c : ℤ → ℂ}
    (hc : ∀ R : ℝ, 0 < R → Summable (fun r : ℤ ↦ ‖c r‖ * R ^ r.natAbs)) :
    let term : ℤ → ℂ → ℂ := fun r z ↦ c r * z ^ (d * r + e) / (1 - q ^ (m * r + a) * z)
    let S : ℂ → ℂ := fun z ↦ ∑' r : ℤ, term r z
    (∀ z : ℂ, z ≠ 0 → (∀ r : ℤ, 1 - q ^ (m * r + a) * z ≠ 0) →
      Summable (fun r : ℤ ↦ term r z) ∧ DifferentiableAt ℂ S z) ∧
    (∀ (r₀ : ℤ) (z₀ : ℂ), z₀ ≠ 0 → (∀ r : ℤ, r ≠ r₀ → 1 - q ^ (m * r + a) * z₀ ≠ 0) →
      DifferentiableAt ℂ (fun z : ℂ ↦ ∑' r : ℤ, if r = r₀ then 0 else term r z) z₀) := by
  intro term S
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqm0 : 0 < ‖q ^ m‖ := by rw [norm_pow]; exact pow_pos hq0 m
  have hqm1 : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  -- Helper: locally uniform convergence of `∑' r, if r ∈ drop then 0 else term r z` near `z₀`
  have hdrop_diff : ∀ (drop : Option ℤ) (z₀ : ℂ), z₀ ≠ 0 →
      (∀ r : ℤ, drop ≠ some r → 1 - q ^ (m * r + a) * z₀ ≠ 0) →
      (Summable (fun r : ℤ ↦ if drop = some r then 0 else term r z₀)) ∧
      DifferentiableAt ℂ (fun z : ℂ ↦ ∑' r : ℤ, if drop = some r then 0 else term r z) z₀ := by
    intro drop z₀ hz₀ hne_r
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    set δ₀ : ℝ := ‖z₀‖ / 2
    have hδ₀ : 0 < δ₀ := half_pos hz₀_pos
    have hnorm_on_δ₀ : ∀ z ∈ Metric.ball z₀ δ₀, ‖z₀‖ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * ‖z₀‖ / 2 := by
      intro z hz
      have hlt : ‖z - z₀‖ < ‖z₀‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm, δ₀] using hz
      have h1 : ‖z₀‖ - ‖z‖ ≤ ‖z - z₀‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z₀ z
      have h2 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      exact ⟨by linarith, by linarith⟩
    -- Tail bounds as `r → +∞` and `r → -∞`
    have hlim_pos : Tendsto (fun n : ℕ ↦ ‖q‖ ^ a * (‖q ^ m‖ ^ n) * (3 * ‖z₀‖ / 2)) atTop (nhds 0) := by
      have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hqm1).const_mul
        (‖q‖ ^ a)).mul_const (3 * ‖z₀‖ / 2)
      simpa only [mul_zero, zero_mul] using h1
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hlim_pos.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hlim_neg : Tendsto (fun n : ℕ ↦ ‖q ^ m‖ ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hqm1
    have heps_neg : 0 < ‖q‖ ^ a * (‖z₀‖ / 2) / 2 := by positivity
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim_neg.eventually (Iio_mem_nhds heps_neg))
    -- Finite set `I = Icc (-N₂) N₁` filtered by `drop ≠ some r`
    let I : Finset ℤ := (Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ)).filter (fun r ↦ drop ≠ some r)
    have hfin_ball : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ c_fin : ℝ, 0 < c_fin ∧
        ∀ r ∈ I, ∀ z ∈ Metric.ball z₀ δ, c_fin ≤ ‖1 - q ^ (m * r + a) * z‖ := by
      have hI_cont : ∀ r ∈ I, ContinuousAt (fun z : ℂ ↦ ‖1 - q ^ (m * r + a) * z‖) z₀ := fun r _ ↦
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).norm
      have hI_pos : ∀ r ∈ I, 0 < ‖1 - q ^ (m * r + a) * z₀‖ := fun r hr ↦
        norm_pos_iff.mpr (hne_r r (Finset.mem_filter.mp hr).2)
      have hI_ev : ∀ᶠ z in 𝓝 z₀, ∀ r ∈ I, ‖1 - q ^ (m * r + a) * z₀‖ / 2 <
          ‖1 - q ^ (m * r + a) * z‖ := by
        rw [Filter.eventually_all_finset]
        intro r hr
        exact (hI_cont r hr).eventually (Ioi_mem_nhds (half_lt_self (hI_pos r hr)))
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hI_ev
      let Smin : Finset ℝ := insert (1 : ℝ) (I.image fun r ↦ ‖1 - q ^ (m * r + a) * z₀‖ / 2)
      have hSne : Smin.Nonempty := Finset.insert_nonempty _ _
      refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, min_le_right _ _, Smin.min' hSne, ?_, fun r hr z hz ↦ ?_⟩
      · rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact one_pos
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy'
          exact half_pos (hI_pos r hr)
      · have hlt : dist z z₀ < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
        exact le_trans (Finset.min'_le Smin _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨r, hr, rfl⟩))) (hball₁ hlt r hr).le
    obtain ⟨δ, hδ, hδ_le, c_fin, hc_fin, hI_lb⟩ := hfin_ball
    set c_lb : ℝ := min (1 / 2) c_fin
    have hc_lb : 0 < c_lb := lt_min (by norm_num) hc_fin
    have hden_lb : ∀ (r : ℤ), drop ≠ some r → ∀ z ∈ Metric.ball z₀ δ,
        c_lb ≤ ‖1 - q ^ (m * r + a) * z‖ := by
      intro r hr z hz
      have hz0 : z ∈ Metric.ball z₀ δ₀ := Metric.ball_subset_ball hδ_le hz
      have hzn := hnorm_on_δ₀ z hz0
      by_cases hmem : r ∈ Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ)
      · exact le_trans (min_le_right _ _) (hI_lb r (Finset.mem_filter.mpr ⟨hmem, hr⟩) z hz)
      · refine le_trans (min_le_left _ _) ?_
        rw [Finset.mem_Icc] at hmem
        by_cases hgt : (N₁ : ℤ) < r
        · have hr_nn : 0 ≤ r := by omega
          have h1 : ‖q ^ (m * r + a) * z‖ ≤ ‖q‖ ^ a * (‖q ^ m‖ ^ r.toNat) * (3 * ‖z₀‖ / 2) := by
            have hmr : (m : ℤ) * r = ((m * r.toNat : ℕ) : ℤ) := by
              have := Int.toNat_of_nonneg hr_nn; push_cast; nlinarith
            rw [norm_mul, norm_zpow, zpow_add₀ hq0.ne', hmr, zpow_natCast, norm_pow, ← pow_mul,
              mul_comm (‖q‖ ^ (m * r.toNat))]
            exact mul_le_mul_of_nonneg_left hzn.2 (by positivity)
          have h2 : ‖q‖ ^ a * (‖q ^ m‖ ^ r.toNat) * (3 * ‖z₀‖ / 2) < 1 / 2 := hN₁ r.toNat (by omega)
          have htri := norm_sub_norm_le (1 : ℂ) (q ^ (m * r + a) * z)
          rw [norm_one] at htri
          linarith
        · have hlt : r < -(N₂ : ℤ) := by omega
          have hnr_nn : 0 ≤ -r := by omega
          have hqm_lt : ‖q ^ m‖ ^ (-r).toNat < ‖q‖ ^ a * (‖z₀‖ / 2) / 2 := hN₂ (-r).toNat (by omega)
          have hbig : 2 < ‖q ^ (m * r + a) * z‖ := by
            have hqpow : ‖q ^ (m * r + a)‖ = ‖q‖ ^ a / (‖q ^ m‖ ^ (-r).toNat) := by
              rw [norm_zpow, zpow_add₀ hq0.ne', show (m : ℤ) * r = -(((m * (-r).toNat : ℕ) : ℤ)) by
                have := Int.toNat_of_nonneg hnr_nn; push_cast; nlinarith,
                zpow_neg, zpow_natCast, norm_pow, ← pow_mul, div_eq_inv_mul]
            rw [norm_mul, hqpow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hqm0 _)]
            have h1 : 2 * ‖q ^ m‖ ^ (-r).toNat < ‖q‖ ^ a * (‖z₀‖ / 2) := by linarith
            have h2 : ‖q‖ ^ a * (‖z₀‖ / 2) ≤ ‖q‖ ^ a * ‖z‖ :=
              mul_le_mul_of_nonneg_left hzn.1 (by positivity)
            linarith
          have htri := norm_sub_norm_le (q ^ (m * r + a) * z) (1 : ℂ)
          rw [norm_sub_rev, norm_one] at htri
          linarith
    -- Uniform M-test on `Metric.ball z₀ δ`
    set M_z : ℝ := max (3 * ‖z₀‖ / 2) (2 / ‖z₀‖)
    have hM_z1 : 1 ≤ M_z := by
      rcases le_or_gt (3 * ‖z₀‖ / 2) 1 with h | h
      · refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ hz₀_pos]; linarith
      · exact le_trans h.le (le_max_left _ _)
    have hM_zpos : 0 < M_z := lt_of_lt_of_le zero_lt_one hM_z1
    set R_z : ℝ := M_z ^ d.natAbs
    have hR_zpos : 0 < R_z := pow_pos hM_zpos _
    have hmaj : Summable (fun r : ℤ ↦ (M_z ^ e.natAbs / c_lb) * (‖c r‖ * R_z ^ r.natAbs)) :=
      (hc R_z hR_zpos).mul_left _
    have hbound : ∀ (r : ℤ) (z : ℂ), z ∈ Metric.ball z₀ δ →
        ‖if drop = some r then 0 else term r z‖ ≤
          (M_z ^ e.natAbs / c_lb) * (‖c r‖ * R_z ^ r.natAbs) := by
      intro r z hz
      split_ifs with hdrop
      · rw [norm_zero]; positivity
      · have hz0 : z ∈ Metric.ball z₀ δ₀ := Metric.ball_subset_ball hδ_le hz
        have hzn := hnorm_on_δ₀ z hz0
        have hz_pos : 0 < ‖z‖ := by linarith
        have hzpow_le : ∀ k : ℤ, ‖z‖ ^ k ≤ M_z ^ k.natAbs := fun k ↦ by
          by_cases hk : 0 ≤ k
          · have hk_eq : k = (k.natAbs : ℤ) := by omega
            conv_lhs => rw [hk_eq]
            rw [zpow_natCast]
            exact pow_le_pow_left₀ hz_pos.le (le_trans hzn.2 (le_max_left _ _)) _
          · have hk_eq : k = -(k.natAbs : ℤ) := by omega
            conv_lhs => rw [hk_eq]
            rw [zpow_neg, zpow_natCast, ← inv_pow]
            have hinv_le : ‖z‖⁻¹ ≤ M_z := by
              refine le_trans ?_ (le_max_right _ _)
              rw [inv_eq_one_div, div_le_div_iff₀ hz_pos hz₀_pos]
              linarith
            exact pow_le_pow_left₀ (inv_nonneg.mpr hz_pos.le) hinv_le _
        have hde : ‖z ^ (d * r + e)‖ ≤ M_z ^ e.natAbs * R_z ^ r.natAbs := by
          rw [norm_zpow, zpow_add₀ hz_pos.ne']
          have h1 : ‖z‖ ^ (d * r) ≤ R_z ^ r.natAbs := by
            have hle := hzpow_le (d * r)
            rwa [Int.natAbs_mul, pow_mul] at hle
          have h2 : ‖z‖ ^ e ≤ M_z ^ e.natAbs := hzpow_le e
          calc ‖z‖ ^ (d * r) * ‖z‖ ^ e ≤ R_z ^ r.natAbs * M_z ^ e.natAbs :=
                mul_le_mul h1 h2 (zpow_nonneg hz_pos.le _) (by positivity)
            _ = M_z ^ e.natAbs * R_z ^ r.natAbs := mul_comm _ _
        dsimp only [term]
        rw [norm_div, norm_mul]
        calc ‖c r‖ * ‖z ^ (d * r + e)‖ / ‖1 - q ^ (m * r + a) * z‖
            ≤ (‖c r‖ * (M_z ^ e.natAbs * R_z ^ r.natAbs)) / c_lb :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hde (norm_nonneg _))
                hc_lb (hden_lb r hdrop z hz)
          _ = (M_z ^ e.natAbs / c_lb) * (‖c r‖ * R_z ^ r.natAbs) := by ring
    have hs_z0 : Summable (fun r : ℤ ↦ if drop = some r then 0 else term r z₀) :=
      Summable.of_norm (hmaj.of_nonneg_of_le
        (fun r ↦ norm_nonneg (if drop = some r then 0 else term r z₀))
        (fun r ↦ hbound r z₀ (Metric.mem_ball_self hδ)))
    have hunif : TendstoUniformlyOn
        (fun (s : Finset ℤ) (z : ℂ) ↦ ∑ r ∈ s, if drop = some r then 0 else term r z)
        (fun z : ℂ ↦ ∑' r : ℤ, if drop = some r then 0 else term r z)
        atTop (Metric.ball z₀ δ) :=
      tendstoUniformlyOn_tsum hmaj hbound
    have hdiff_on : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∑' r : ℤ, if drop = some r then 0 else term r z) (Metric.ball z₀ δ) := by
      refine hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Filter.Eventually.of_forall fun s ↦ ?_) Metric.isOpen_ball
      classical
      induction s using Finset.induction_on with
      | empty => simp [differentiableOn_const]
      | insert r t hrt ih =>
        simp_rw [Finset.sum_insert hrt]
        refine DifferentiableOn.add ?_ ih
        by_cases hd : drop = some r
        · simp only [hd, ↓reduceIte]; exact differentiableOn_const 0
        · simp only [hd, ↓reduceIte]
          intro z hz
          have hzne : z ≠ 0 := by
            have := (hnorm_on_δ₀ z (Metric.ball_subset_ball hδ_le hz)).1
            exact norm_pos_iff.mp (by linarith)
          have hden_ne : 1 - q ^ (m * r + a) * z ≠ 0 :=
            norm_pos_iff.mp (lt_of_lt_of_le hc_lb (hden_lb r hd z hz))
          have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ c r * w ^ (d * r + e)) z :=
            (differentiableAt_id.zpow (Or.inl hzne)).const_mul _
          have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - q ^ (m * r + a) * w) z :=
            (differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id)
          exact (hnum.div hden hden_ne).differentiableWithinAt
    exact ⟨hs_z0, hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))⟩
  refine ⟨fun z hz hne ↦ ?_, fun r₀ z₀ hz₀ hne ↦ ?_⟩
  · have h := hdrop_diff none z hz (fun r _ ↦ hne r)
    have hfn : (fun r : ℤ ↦ if (none : Option ℤ) = some r then 0 else term r z) =
        fun r : ℤ ↦ term r z := funext fun _ ↦ ite_eq_right (by simp)
    have hfn2 : (fun w : ℂ ↦ ∑' r : ℤ, if (none : Option ℤ) = some r then 0 else term r w) = S :=
      funext fun w ↦ tsum_congr fun _ ↦ ite_eq_right (by simp)
    rw [hfn, hfn2] at h
    exact h
  · have h := (hdrop_diff (some r₀) z₀ hz₀ (fun r hr ↦ hne r (fun h ↦ hr (congrArg some h.symm)))).2
    have hfn : (fun w : ℂ ↦ ∑' r : ℤ, if some r₀ = some r then 0 else term r w) =
        fun w : ℂ ↦ ∑' r : ℤ, if r = r₀ then 0 else term r w := funext fun w ↦
      tsum_congr fun r ↦ by
        by_cases hr : r = r₀
        · subst hr; simp
        · simp [hr, Ne.symm hr]
    rw [hfn] at h
    exact h

/-- Vanishing Laurent coefficients of a Gaussian-decay Lambert series on a pole-free circle. -/
lemma gaussian_lambert_coeff {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) (a d e : ℤ) {c : ℤ → ℂ}
    (hc : ∀ R : ℝ, 0 < R → Summable (fun r : ℤ ↦ ‖c r‖ * R ^ r.natAbs)) :
    let term : ℤ → ℂ → ℂ := fun r z ↦ c r * z ^ (d * r + e) / (1 - q ^ (m * r + a) * z)
    let S : ℂ → ℂ := fun z ↦ ∑' r : ℤ, term r z
    ∀ {ρ : ℝ} (_hρ : 0 < ρ), ‖q‖ ^ a * ρ < 1 → ‖q‖ ^ ((m : ℤ) - a) / ρ < 1 →
      ∀ k : ℤ, (∀ r s : ℤ, sg r = sg s → d * r + e + s ≠ k) →
        laurentCoeff S k ρ = 0 := by
  intro term S ρ hρ hα₁ hα₂ k hk
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  · -- Compute Laurent coefficient `laurentCoeff S k ρ = 0` via double-series expansion
    set α₁ : ℝ := ‖q‖ ^ a * ρ
    set α₂ : ℝ := ‖q‖ ^ ((m : ℤ) - a) / ρ
    have hα₁0 : 0 ≤ α₁ := by positivity
    have hα₂0 : 0 ≤ α₂ := by positivity
    have h1α₁ : 0 < 1 - α₁ := sub_pos.mpr hα₁
    have h1α₂ : 0 < 1 - α₂ := sub_pos.mpr hα₂
    let g2 : ℤ × ℤ → ℂ := fun p ↦
      if sg p.1 = sg p.2 then sg p.1 * c p.1 * q ^ ((m * p.1 + a) * p.2) else 0
    have hnorm_g2 : Summable (fun p : ℤ × ℤ ↦ ‖g2 p‖ * ρ ^ (d * p.1 + e + p.2)) := by
      -- Bound for `r ≥ 0, s ≥ 0` and `r < 0, s < 0`
      set R_ρ : ℝ := (max ρ ρ⁻¹) ^ d.natAbs
      have hR_ρ_pos : 0 < R_ρ := pow_pos (lt_of_lt_of_le hρ (le_max_left _ _)) _
      have hρ_pow : ∀ r : ℤ, ρ ^ (d * r + e) ≤ ρ ^ e * R_ρ ^ r.natAbs := fun r ↦ by
        rw [zpow_add₀ hρ.ne', mul_comm (ρ ^ (d * r))]
        refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hρ.le _)
        by_cases h0 : 0 ≤ d * r
        · rw [show d * r = ((d * r).natAbs : ℤ) by omega, zpow_natCast, Int.natAbs_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ hρ.le (le_max_left _ _) _) _
        · rw [show d * r = -((d * r).natAbs : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
            Int.natAbs_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) (le_max_right _ _) _) _
      have hs_r : Summable (fun r : ℤ ↦ ‖c r‖ * ρ ^ e * R_ρ ^ r.natAbs) := by
        refine ((hc R_ρ hR_ρ_pos).mul_left (ρ ^ e)).congr fun r ↦ by ring
      have hs_s1 : Summable (fun s : ℤ ↦ if 0 ≤ s then α₁ ^ s else 0) := by
        let φ : ℕ → ℤ := fun n ↦ (n : ℤ)
        rw [← (Int.ofNat_injective).summable_iff]
        · refine (summable_geometric_of_lt_one hα₁0 hα₁).congr fun n ↦ ?_
          simp only [Function.comp_def, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte,
            zpow_natCast]
        · intro s hs
          have hnot : ¬ 0 ≤ s := fun h ↦ hs ⟨s.toNat, Int.toNat_of_nonneg h⟩
          simp only [hnot, ↓reduceIte]
      have hs_s2 : Summable (fun s : ℤ ↦ if s < 0 then α₂ ^ (-s) else 0) := by
        let φ : ℕ → ℤ := fun n ↦ -((n + 1 : ℕ) : ℤ)
        have hφ : Function.Injective φ := fun a b h ↦ by simp only [φ] at h; omega
        rw [← hφ.summable_iff]
        · refine ((summable_geometric_of_lt_one hα₂0 hα₂).comp_injective
            Nat.succ_injective).congr fun n ↦ ?_
          have hlt : -((n + 1 : ℕ) : ℤ) < 0 := by omega
          simp only [Function.comp_def, φ, hlt, ↓reduceIte, neg_neg, zpow_natCast]
        · intro s hs
          have hnot : ¬ s < 0 := fun h ↦ hs ⟨(-s - 1).toNat, by simp only [φ]; omega⟩
          simp only [hnot, ↓reduceIte]
      let fMaj : ℤ → ℝ := fun r ↦ ‖c r‖ * ρ ^ e * R_ρ ^ r.natAbs
      let gMaj : ℤ → ℝ := fun s ↦
        (if 0 ≤ s then α₁ ^ s else 0) + (if s < 0 then α₂ ^ (-s) else 0)
      have hfMaj_nn : ∀ r : ℤ, 0 ≤ fMaj r := fun r ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (zpow_nonneg hρ.le _)) (pow_nonneg hR_ρ_pos.le _)
      have hgMaj_nn : ∀ s : ℤ, 0 ≤ gMaj s := fun s ↦
        add_nonneg (by split_ifs <;> [exact zpow_nonneg hα₁0 _; exact le_rfl])
          (by split_ifs <;> [exact zpow_nonneg hα₂0 _; exact le_rfl])
      have hgMaj_s : Summable gMaj := hs_s1.add hs_s2
      have hmaj : Summable (fun p : ℤ × ℤ ↦ fMaj p.1 * gMaj p.2) :=
        Summable.mul_of_nonneg hs_r hgMaj_s hfMaj_nn hgMaj_nn
      refine hmaj.of_nonneg_of_le (fun p ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hρ.le _))
        fun ⟨r, s⟩ ↦ ?_
      dsimp only [g2, fMaj, gMaj]
      have hm_z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      by_cases hsg : sg r = sg s
      · simp only [hsg, ↓reduceIte]
        rw [sg_eq_iff] at hsg
        rcases hsg with ⟨hr, hs⟩ | ⟨hr, hs⟩
        · have h1 : ‖q‖ ^ ((m * r + a) * s) * ρ ^ s ≤ α₁ ^ s := by
            have hmr : 0 ≤ (m : ℤ) * r := mul_nonneg (Int.natCast_nonneg m) hr
            have hexp : a * s ≤ (m * r + a) * s := by nlinarith
            have hqle : ‖q‖ ^ ((m * r + a) * s) ≤ ‖q‖ ^ (a * s) :=
              (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hexp
            rw [show α₁ ^ s = ‖q‖ ^ (a * s) * ρ ^ s by simp only [α₁, mul_zpow, ← zpow_mul]]
            exact mul_le_mul_of_nonneg_right hqle (zpow_nonneg hρ.le _)
          rw [sg_of_nonneg hs, one_mul, norm_mul, norm_zpow, zpow_add₀ hρ.ne',
            show ‖c r‖ * ‖q‖ ^ ((m * r + a) * s) * (ρ ^ (d * r + e) * ρ ^ s) =
              (‖c r‖ * ρ ^ (d * r + e)) * (‖q‖ ^ ((m * r + a) * s) * ρ ^ s) by ring]
          have hnot : ¬ s < 0 := not_lt.mpr hs
          simp only [hs, ↓reduceIte, hnot, add_zero]
          calc (‖c r‖ * ρ ^ (d * r + e)) * (‖q‖ ^ ((m * r + a) * s) * ρ ^ s)
              ≤ (‖c r‖ * (ρ ^ e * R_ρ ^ r.natAbs)) * α₁ ^ s :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hρ_pow r) (norm_nonneg _)) h1
                  (by positivity) (by positivity)
            _ = (‖c r‖ * ρ ^ e * R_ρ ^ r.natAbs) * α₁ ^ s := by ring
        · have h1 : ‖q‖ ^ ((m * r + a) * s) * ρ ^ s ≤ α₂ ^ (-s) := by
            have hmr : 0 ≤ (m : ℤ) * (-r - 1) := mul_nonneg (Int.natCast_nonneg m) (by omega)
            have hexp : ((m : ℤ) - a) * (-s) ≤ (m * r + a) * s := by nlinarith
            have hqle : ‖q‖ ^ ((m * r + a) * s) ≤ ‖q‖ ^ (((m : ℤ) - a) * (-s)) :=
              (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hexp
            have hα2 : α₂ ^ (-s) = ‖q‖ ^ (((m : ℤ) - a) * (-s)) * ρ ^ s := by
              rw [show α₂ ^ (-s) = (‖q‖ ^ ((m : ℤ) - a)) ^ (-s) * (ρ⁻¹) ^ (-s) by
                  simp only [α₂, div_eq_mul_inv, mul_zpow],
                ← zpow_mul, inv_zpow, zpow_neg, inv_inv]
            rw [hα2]
            exact mul_le_mul_of_nonneg_right hqle (zpow_nonneg hρ.le _)
          rw [sg_of_neg hs, neg_one_mul, neg_mul, norm_neg, norm_mul, norm_zpow, zpow_add₀ hρ.ne',
            show ‖c r‖ * ‖q‖ ^ ((m * r + a) * s) * (ρ ^ (d * r + e) * ρ ^ s) =
              (‖c r‖ * ρ ^ (d * r + e)) * (‖q‖ ^ ((m * r + a) * s) * ρ ^ s) by ring]
          have hnot : ¬ 0 ≤ s := not_le.mpr hs
          simp only [hs, ↓reduceIte, hnot, zero_add]
          calc (‖c r‖ * ρ ^ (d * r + e)) * (‖q‖ ^ ((m * r + a) * s) * ρ ^ s)
              ≤ (‖c r‖ * (ρ ^ e * R_ρ ^ r.natAbs)) * α₂ ^ (-s) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hρ_pow r) (norm_nonneg _)) h1
                  (by positivity) (by positivity)
            _ = (‖c r‖ * ρ ^ e * R_ρ ^ r.natAbs) * α₂ ^ (-s) := by ring
      · simp only [hsg, ↓reduceIte, norm_zero, zero_mul]
        exact mul_nonneg (hfMaj_nn r) (hgMaj_nn s)
    -- Regroup by power `j = d * r + e + s`
    let eg : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (d * p.1 + e + p.2, p.1)
        invFun := fun p ↦ (p.2, p.1 - d * p.2 - e)
        left_inv := fun ⟨r, s⟩ ↦ Prod.ext rfl (by ring)
        right_inv := fun ⟨j, r⟩ ↦ Prod.ext (by ring) rfl }
    let C : ℤ → ℂ := fun j ↦ ∑' r : ℤ, g2 (r, j - d * r - e)
    have hreidx_norm : Summable (fun p : ℤ × ℤ ↦ ‖g2 (p.2, p.1 - d * p.2 - e)‖ * ρ ^ p.1) := by
      refine (eg.symm.summable_iff.mpr hnorm_g2).congr fun ⟨j, r⟩ ↦ ?_
      simp only [Function.comp_def, eg, Equiv.coe_fn_symm_mk]
      rw [show d * r + e + (j - d * r - e) = j by ring]
    have hinner_norm : ∀ j : ℤ, Summable (fun r : ℤ ↦ ‖g2 (r, j - d * r - e)‖) := by
      intro j
      have hj := (hreidx_norm.comp_injective (Prod.mk_right_injective j)).mul_right (ρ ^ (-j))
      refine hj.congr fun r ↦ ?_
      simp only [Function.comp_def, mul_assoc, ← zpow_add₀ hρ.ne', add_neg_cancel, zpow_zero, mul_one]
    have hC_summ : Summable (fun j : ℤ ↦ ‖C j‖ * ρ ^ j) := by
      have houter : Summable (fun j : ℤ ↦ ∑' r : ℤ, ‖g2 (r, j - d * r - e)‖ * ρ ^ j) :=
        (hreidx_norm.hasSum.prod_fiberwise fun j ↦
          ((hinner_norm j).mul_right (ρ ^ j)).hasSum).summable
      refine houter.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hinner_norm j)) (zpow_nonneg hρ.le j)
    have hsum_S : ∀ z : ℂ, ‖z‖ = ρ → HasSum (fun j : ℤ ↦ C j * z ^ j) (S z) := by
      intro z hz
      have hzne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hρ)
      have hg2_z_norm : Summable (fun p : ℤ × ℤ ↦ ‖g2 p * z ^ (d * p.1 + e + p.2)‖) :=
        hnorm_g2.congr fun p ↦ by rw [norm_mul, norm_zpow, hz]
      have hg2_z : Summable (fun p : ℤ × ℤ ↦ g2 p * z ^ (d * p.1 + e + p.2)) :=
        Summable.of_norm hg2_z_norm
      have hreidx_z : Summable (fun p : ℤ × ℤ ↦ g2 (p.2, p.1 - d * p.2 - e) * z ^ p.1) := by
        refine (eg.symm.summable_iff.mpr hg2_z).congr fun ⟨j, r⟩ ↦ ?_
        simp only [Function.comp_def, eg, Equiv.coe_fn_symm_mk]
        rw [show d * r + e + (j - d * r - e) = j by ring]
      -- Inner geometric series over `s` gives `term r z`
      have hinner_r : ∀ r : ℤ,
          (∑' s : ℤ, g2 (r, s) * z ^ (d * r + e + s)) = term r z := by
        intro r
        set w : ℂ := q ^ (m * r + a) * z
        by_cases hr : 0 ≤ r
        · have hw_lt : ‖w‖ < 1 := by
            have hexp : a ≤ m * r + a := by nlinarith
            have hqle : ‖q‖ ^ (m * r + a) ≤ ‖q‖ ^ a :=
              (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hexp
            calc ‖w‖ = ‖q‖ ^ (m * r + a) * ρ := by simp only [w, norm_mul, norm_zpow, hz]
              _ ≤ ‖q‖ ^ a * ρ := mul_le_mul_of_nonneg_right hqle hρ.le
              _ < 1 := hα₁
          have hrew : (∑' s : ℤ, g2 (r, s) * z ^ (d * r + e + s)) =
              c r * z ^ (d * r + e) * ∑' n : ℕ, w ^ n := by
            have hterm : ∀ n : ℕ,
                c r * z ^ (d * r + e) * w ^ n = g2 (r, (n : ℤ)) * z ^ (d * r + e + (n : ℤ)) :=
              fun n ↦ by
                have hsg : sg r = sg (n : ℤ) := by
                  rw [sg_of_nonneg hr, sg_of_nonneg (Int.natCast_nonneg n)]
                have hqpow : (q ^ (m * r + a)) ^ n = q ^ ((m * r + a) * (n : ℤ)) := by
                  rw [← zpow_natCast (q ^ (m * r + a)) n, ← zpow_mul]
                simp only [g2, hsg, ↓reduceIte, sg_of_nonneg (Int.natCast_nonneg n), one_mul, w,
                  mul_pow, hqpow, zpow_add₀ hzne, zpow_natCast]
                ring
            rw [← tsum_mul_left]
            refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ (n.1 : ℤ))
              (fun a b h ↦ Subtype.ext (Int.ofNat.inj h)) ?_ (fun n ↦ (hterm n.1).symm)
            intro s hs
            have hge : 0 ≤ s := by
              by_contra hlt
              have hsg : sg r ≠ sg s := by
                rw [sg_of_nonneg hr, sg_of_neg (not_le.mp hlt)]; norm_num
              exact hs (by simp only [g2, hsg, ↓reduceIte, zero_mul])
            have hsn : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hge
            refine ⟨⟨s.toNat, ?_⟩, hsn⟩
            intro h0
            dsimp only at h0
            have h1 := hterm s.toNat
            rw [hsn, h0] at h1
            exact hs h1.symm
          rw [hrew, tsum_geometric_of_norm_lt_one hw_lt, ← div_eq_mul_inv]
        · have hr_neg : r < 0 := not_le.mp hr
          have hw_ne : w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hqne) hzne
          have hwi_lt : ‖w⁻¹‖ < 1 := by
            have hexp : (m : ℤ) - a ≤ -(m * r + a) := by nlinarith
            have hqle : ‖q‖ ^ (-(m * r + a)) ≤ ‖q‖ ^ ((m : ℤ) - a) :=
              (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hexp
            calc ‖w⁻¹‖ = ‖q‖ ^ (-(m * r + a)) / ρ := by
                  simp only [w, norm_inv, norm_mul, norm_zpow, hz, zpow_neg, div_eq_inv_mul, mul_inv]
                  ring
              _ ≤ ‖q‖ ^ ((m : ℤ) - a) / ρ := div_le_div_of_nonneg_right hqle hρ.le
              _ < 1 := hα₂
          have hrew : (∑' s : ℤ, g2 (r, s) * z ^ (d * r + e + s)) =
              -(c r * z ^ (d * r + e) * w⁻¹) * ∑' n : ℕ, (w⁻¹) ^ n := by
            let φ : ℕ → ℤ := fun n ↦ -((n + 1 : ℕ) : ℤ)
            have hterm : ∀ n : ℕ,
                -(c r * z ^ (d * r + e) * w⁻¹) * (w⁻¹) ^ n =
                  g2 (r, φ n) * z ^ (d * r + e + φ n) := fun n ↦ by
              have hlt : φ n < 0 := by simp only [φ]; omega
              have hsg : sg r = sg (φ n) := by rw [sg_of_neg hr_neg, sg_of_neg hlt]
              have hzp : q ^ ((m * r + a) * φ n) * z ^ (d * r + e + φ n) =
                  z ^ (d * r + e) * w⁻¹ * (w⁻¹) ^ n := by
                rw [zpow_add₀ hzne, mul_assoc (z ^ (d * r + e)) w⁻¹,
                  show w⁻¹ * (w⁻¹) ^ n = (w⁻¹) ^ (n + 1) by rw [pow_succ'],
                  show (w⁻¹) ^ (n + 1) = w ^ (φ n) by
                    simp only [φ, zpow_neg, zpow_natCast, inv_pow],
                  show w ^ (φ n) = q ^ ((m * r + a) * φ n) * z ^ (φ n) by
                    simp only [w, mul_zpow, ← zpow_mul]]
                ring
              simp only [g2, hsg, ↓reduceIte, sg_of_neg hlt, neg_one_mul]
              linear_combination (c r) * hzp
            rw [← tsum_mul_left]
            refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ φ n.1)
              (fun a b h ↦ Subtype.ext (by simp only [φ] at h; omega)) ?_
              (fun n ↦ (hterm n.1).symm)
            intro s hs
            have hlt : s < 0 := by
              by_contra hge
              have hsg : sg r ≠ sg s := by
                rw [sg_of_neg hr_neg, sg_of_nonneg (not_lt.mp hge)]; norm_num
              exact hs (by simp only [g2, hsg, ↓reduceIte, zero_mul])
            have hφs : φ (-s - 1).toNat = s := by simp only [φ]; omega
            refine ⟨⟨(-s - 1).toNat, ?_⟩, hφs⟩
            intro h0
            dsimp only at h0
            have h1 := hterm (-s - 1).toNat
            rw [hφs, h0] at h1
            exact hs h1.symm
          rw [hrew, tsum_geometric_of_norm_lt_one hwi_lt]
          have h1w : 1 - w ≠ 0 := by
            intro h0
            have h1 : ‖w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
            rw [norm_inv, h1, inv_one] at hwi_lt; linarith
          have h1wi : 1 - w⁻¹ ≠ 0 := by
            intro h0
            have h1 : ‖w⁻¹‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
            linarith
          have halg : -w⁻¹ * (1 - w⁻¹)⁻¹ = 1 / (1 - w) := by
            rw [eq_div_iff h1w]
            have h1 : -w⁻¹ * (1 - w) = 1 - w⁻¹ := by
              rw [mul_sub, mul_one, neg_mul, inv_mul_cancel₀ hw_ne]; ring
            calc -w⁻¹ * (1 - w⁻¹)⁻¹ * (1 - w) = (-w⁻¹ * (1 - w)) * (1 - w⁻¹)⁻¹ := by ring
              _ = (1 - w⁻¹) * (1 - w⁻¹)⁻¹ := by rw [h1]
              _ = 1 := mul_inv_cancel₀ h1wi
          dsimp only [term]
          change -(c r * z ^ (d * r + e) * w⁻¹) * (1 - w⁻¹)⁻¹ = c r * z ^ (d * r + e) / (1 - w)
          calc -(c r * z ^ (d * r + e) * w⁻¹) * (1 - w⁻¹)⁻¹
              = (c r * z ^ (d * r + e)) * (-w⁻¹ * (1 - w⁻¹)⁻¹) := by ring
            _ = (c r * z ^ (d * r + e)) * (1 / (1 - w)) := by rw [halg]
            _ = c r * z ^ (d * r + e) / (1 - w) := by ring
      have hS_eq : S z = ∑' j : ℤ, C j * z ^ j := by
        have h1 : S z = ∑' p : ℤ × ℤ, g2 p * z ^ (d * p.1 + e + p.2) := by
          rw [hg2_z.tsum_prod' (fun r ↦ hg2_z.comp_injective (Prod.mk_right_injective r))]
          exact tsum_congr fun r ↦ (hinner_r r).symm
        have h2 : (∑' p : ℤ × ℤ, g2 p * z ^ (d * p.1 + e + p.2)) =
            ∑' p : ℤ × ℤ, g2 (p.2, p.1 - d * p.2 - e) * z ^ p.1 := by
          rw [← eg.symm.tsum_eq]
          refine tsum_congr fun ⟨j, r⟩ ↦ ?_
          simp only [eg, Equiv.coe_fn_symm_mk]
          rw [show d * r + e + (j - d * r - e) = j by ring]
        rw [h1, h2, hreidx_z.tsum_prod'
          (fun j ↦ (Summable.of_norm (hinner_norm j)).mul_right (z ^ j))]
        refine tsum_congr fun j ↦ ?_
        simp only [C, tsum_mul_right]
      have hC_z : Summable (fun j : ℤ ↦ C j * z ^ j) :=
        Summable.of_norm (hC_summ.congr fun j ↦ by rw [norm_mul, norm_zpow, hz])
      rw [hS_eq]
      exact hC_z.hasSum
    rw [← laurentCoeff_unique_of_hasSum hρ hC_summ hsum_S k]
    dsimp only [C]
    rw [show (fun r : ℤ ↦ g2 (r, k - d * r - e)) = fun _ ↦ 0 from funext fun r ↦ by
      dsimp only [g2]
      split_ifs with hsg
      · exfalso
        exact hk r (k - d * r - e) hsg (by ring)
      · rfl, tsum_zero]

/-- Bundled holomorphy, single-term splitting, and vanishing Laurent coefficients of a Gaussian-decay
Lambert series `S z = ∑' r : ℤ, c r * z ^ (d * r + e) / (1 - q ^ (m * r + a) * z)`. -/
lemma gaussian_lambert_props {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) (a d e : ℤ) {c : ℤ → ℂ}
    (hc : ∀ R : ℝ, 0 < R → Summable (fun r : ℤ ↦ ‖c r‖ * R ^ r.natAbs)) :
    let term : ℤ → ℂ → ℂ := fun r z ↦ c r * z ^ (d * r + e) / (1 - q ^ (m * r + a) * z)
    let S : ℂ → ℂ := fun z ↦ ∑' r : ℤ, term r z
    (∀ z : ℂ, z ≠ 0 → (∀ r : ℤ, 1 - q ^ (m * r + a) * z ≠ 0) →
      Summable (fun r : ℤ ↦ term r z) ∧ DifferentiableAt ℂ S z) ∧
    (∀ (r₀ : ℤ) (z₀ : ℂ), z₀ ≠ 0 → (∀ r : ℤ, r ≠ r₀ → 1 - q ^ (m * r + a) * z₀ ≠ 0) →
      DifferentiableAt ℂ (fun z : ℂ ↦ ∑' r : ℤ, if r = r₀ then 0 else term r z) z₀) ∧
    (∀ {ρ : ℝ} (_hρ : 0 < ρ), ‖q‖ ^ a * ρ < 1 → ‖q‖ ^ ((m : ℤ) - a) / ρ < 1 →
      ∀ k : ℤ, (∀ r s : ℤ, sg r = sg s → d * r + e + s ≠ k) →
        laurentCoeff S k ρ = 0) :=
  let ⟨h1, h2⟩ := gaussian_lambert_diff hq0 hq1 hm a d e hc
  ⟨h1, h2, gaussian_lambert_coeff hq0 hq1 hm a d e hc⟩

/-! ### Row 10.4.6: Hickerson's Theorem 2.2 (`p9:thm:A-expansion`) -/

/-- **Theorem 10.4.6** (`p9:thm:A-expansion`, Hickerson Thm. 2.2).
For `0 < ‖q‖ < 1` and `x, z ∈ ℂˣ \ q^ℤ`,
`A(z, x, q) = j(x³ z, q³) g(x, q) - ∑_{r ∈ ℤ} (-1)^r q^{3r(r+1)/2} x^{3r+1} z^{r+1} / (1 - q^{3r+1} z)`
`- ∑_{r ∈ ℤ} (-1)^r q^{3r(r+3)/2 + 1} x^{-3r-1} z^{-r-1} / (1 - q^{3r+1} z⁻¹)`. -/
theorem A_expansion {q x z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hz0 : z ≠ 0) (hxnot : ∀ k : ℤ, x ≠ q ^ k) (hznot : ∀ k : ℤ, z ≠ q ^ k) :
    A z x q = j (x ^ 3 * z) (q ^ 3) * g x q -
      (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2) * x ^ (3 * r + 1) * z ^ (r + 1) /
        (1 - q ^ (3 * r + 1) * z)) -
      (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (3 * r * (r + 3) / 2 + 1) * x ^ (-3 * r - 1) * z ^ (-r - 1) /
        (1 - q ^ (3 * r + 1) * z⁻¹)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq3ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hqne
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hjx_ne : j x q ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hx0).mp h0
    exact hxnot k hk
  let cL : ℤ → ℂ := fun r ↦ (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2) * x ^ (3 * r + 1)
  let cM : ℤ → ℂ := fun r ↦ (-1 : ℂ) ^ r * q ^ (3 * r * (r + 3) / 2 + 1) * x ^ (-3 * r - 1)
  let L : ℂ → ℂ := fun w ↦ ∑' r : ℤ, cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w)
  let SM : ℂ → ℂ := fun w ↦ ∑' r : ℤ, cM r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w)
  let M : ℂ → ℂ := fun w ↦ SM w⁻¹
  let F_raw : ℂ → ℂ := fun w ↦ A w x q + L w + M w
  -- Gaussian decay of `cL` and `cM`
  have hcL : ∀ R : ℝ, 0 < R → Summable (fun r : ℤ ↦ ‖cL r‖ * R ^ r.natAbs) := by
    intro R hR
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hR' : 0 < (max ‖x‖ ‖x‖⁻¹) ^ 3 * R := by positivity
    have hg := (summable_gaussian_int hq0 hq1 (α := 3) (by omega) (β := 3) hR').mul_left ‖x‖
    refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
    have hexp : 3 * r * (r + 1) / 2 = (3 : ℤ) * (r * (r - 1) / 2) + 3 * r := by
      have hdvd : (2 : ℤ) ∣ r * (r - 1) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      have h1 := Int.mul_ediv_cancel' hdvd
      have h2 : 3 * r * (r + 1) = 2 * (3 * (r * (r - 1) / 2) + 3 * r) := by linarith
      rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hx3r : ‖x‖ ^ (3 * r) ≤ ((max ‖x‖ ‖x‖⁻¹) ^ 3) ^ r.natAbs := by
      by_cases hr : 0 ≤ r
      · rw [show 3 * r = ((3 * r.natAbs : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx_pos.le (le_max_left _ _) _) _
      · rw [show 3 * r = -((3 * r.natAbs : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          ← inv_pow, pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le) (le_max_right _ _) _) _
    dsimp only [cL]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
      norm_zpow, hexp, zpow_add_one₀ hx_pos.ne', mul_pow]
    calc ‖q‖ ^ ((3 : ℤ) * (r * (r - 1) / 2) + 3 * r) * (‖x‖ ^ (3 * r) * ‖x‖) * R ^ r.natAbs
        = ‖x‖ * (‖q‖ ^ ((3 : ℤ) * (r * (r - 1) / 2) + 3 * r) * (‖x‖ ^ (3 * r) * R ^ r.natAbs)) := by ring
      _ ≤ ‖x‖ * (‖q‖ ^ ((3 : ℤ) * (r * (r - 1) / 2) + 3 * r) *
            (((max ‖x‖ ‖x‖⁻¹) ^ 3) ^ r.natAbs * R ^ r.natAbs)) := by gcongr
  have hcM : ∀ R : ℝ, 0 < R → Summable (fun r : ℤ ↦ ‖cM r‖ * R ^ r.natAbs) := by
    intro R hR
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hR' : 0 < (max ‖x‖ ‖x‖⁻¹) ^ 3 * R := by positivity
    have hg := (summable_gaussian_int hq0 hq1 (α := 3) (by omega) (β := 6) hR').mul_left (‖q‖ * ‖x‖⁻¹)
    refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
    have hexp : 3 * r * (r + 3) / 2 + 1 = ((3 : ℤ) * (r * (r - 1) / 2) + 6 * r) + 1 := by
      have hdvd : (2 : ℤ) ∣ r * (r - 1) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      have h1 := Int.mul_ediv_cancel' hdvd
      have h2 : 3 * r * (r + 3) = 2 * (3 * (r * (r - 1) / 2) + 6 * r) := by linarith
      rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hx3r : ‖x‖ ^ (-3 * r) ≤ ((max ‖x‖ ‖x‖⁻¹) ^ 3) ^ r.natAbs := by
      by_cases hr : 0 ≤ r
      · rw [show -3 * r = -((3 * r.natAbs : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          ← inv_pow, pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le) (le_max_right _ _) _) _
      · rw [show -3 * r = ((3 * r.natAbs : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx_pos.le (le_max_left _ _) _) _
    dsimp only [cM]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
      norm_zpow, hexp, zpow_add_one₀ hq0.ne', zpow_sub_one₀ hx_pos.ne', mul_pow]
    calc ‖q‖ ^ ((3 : ℤ) * (r * (r - 1) / 2) + 6 * r) * ‖q‖ * (‖x‖ ^ (-3 * r) * ‖x‖⁻¹) * R ^ r.natAbs
        = ‖q‖ * ‖x‖⁻¹ * (‖q‖ ^ ((3 : ℤ) * (r * (r - 1) / 2) + 6 * r) *
            (‖x‖ ^ (-3 * r) * R ^ r.natAbs)) := by ring
      _ ≤ ‖q‖ * ‖x‖⁻¹ * (‖q‖ ^ ((3 : ℤ) * (r * (r - 1) / 2) + 6 * r) *
            (((max ‖x‖ ‖x‖⁻¹) ^ 3) ^ r.natAbs * R ^ r.natAbs)) := by gcongr
  obtain ⟨hL_diff, hL_drop, hL_coeff⟩ :=
    gaussian_lambert_props hq0 hq1 (m := 3) (by omega) 1 1 1 hcL
  obtain ⟨hSM_diff, hSM_drop, hSM_coeff⟩ :=
    gaussian_lambert_props hq0 hq1 (m := 3) (by omega) 1 1 1 hcM
  -- Pole set `P = q^ℤ`
  let P : Set ℂ := {w : ℂ | ∃ k : ℤ, w ^ 1 = (q ^ 1) ^ k}
  have hP_iff : ∀ w : ℂ, w ∈ P ↔ ∃ k : ℤ, w = q ^ k := fun w ↦ by
    simp only [P, Set.mem_ofPred_eq, pow_one]
  obtain ⟨hP_disc, hP_closed⟩ := pow_mem_qpow_discrete hq0 hq1 (b := 1) (m := 1) le_rfl le_rfl
  -- Functional equations for `L`, `M`, `F_raw` off `P`
  have hL_fe : ∀ w : ℂ, w ≠ 0 → L (q ^ 3 * w) = -x ^ (-3 : ℤ) * w⁻¹ * L w := by
    intro w hw
    let eShift : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
    simp only [L]
    rw [← tsum_mul_left]
    conv_rhs => rw [← eShift.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    change cL r * (q ^ 3 * w) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * (q ^ 3 * w)) =
      -x ^ (-3 : ℤ) * w⁻¹ * (cL (r + 1) * w ^ (1 * (r + 1) + 1) / (1 - q ^ (3 * (r + 1) + 1) * w))
    dsimp only [cL]
    have hqexp : 3 * r * (r + 1) / 2 + 3 * (r + 1) = 3 * (r + 1) * (r + 1 + 1) / 2 := by
      have hdvd : (2 : ℤ) ∣ r * (r + 1) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have h3 : 3 * r * (r + 1) = 2 * (3 * r * (r + 1) / 2) := by
        have : (2 : ℤ) ∣ 3 * r * (r + 1) := by
          rcases hdvd with ⟨t, ht⟩; exact ⟨3 * t, by linarith⟩
        exact (Int.mul_ediv_cancel' this).symm
      have h2 : 3 * (r + 1) * (r + 1 + 1) = 2 * (3 * r * (r + 1) / 2 + 3 * (r + 1)) := by linarith
      rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hpow_q : q ^ (3 * r * (r + 1) / 2) * (q ^ 3) ^ (1 * r + 1) =
        q ^ (3 * (r + 1) * (r + 1 + 1) / 2) := by
      rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hqne, Nat.cast_ofNat, one_mul, hqexp]
    have hden_eq : q ^ (3 * r + 1) * (q ^ 3 * w) = q ^ (3 * (r + 1) + 1) * w := by
      rw [← mul_assoc, ← zpow_natCast q 3, ← zpow_add₀ hqne, Nat.cast_ofNat]
      congr 2; ring
    have hx_eq : x ^ (3 * r + 1) = x ^ (-3 : ℤ) * x ^ (3 * (r + 1) + 1) := by
      rw [← zpow_add₀ hx0]; congr 1; ring
    have hw_eq : w ^ (1 * r + 1) = w⁻¹ * w ^ (1 * (r + 1) + 1) := by
      rw [← zpow_neg_one, ← zpow_add₀ hw]; congr 1; ring
    have hs_eq : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r + 1)) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    rw [mul_zpow, hden_eq]
    calc (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2) * x ^ (3 * r + 1) *
            ((q ^ 3) ^ (1 * r + 1) * w ^ (1 * r + 1)) / (1 - q ^ (3 * (r + 1) + 1) * w)
        = (-1 : ℂ) ^ r * (q ^ (3 * r * (r + 1) / 2) * (q ^ 3) ^ (1 * r + 1)) *
            x ^ (3 * r + 1) * w ^ (1 * r + 1) / (1 - q ^ (3 * (r + 1) + 1) * w) := by ring
      _ = -((-1 : ℂ) ^ (r + 1)) * q ^ (3 * (r + 1) * (r + 1 + 1) / 2) *
            (x ^ (-3 : ℤ) * x ^ (3 * (r + 1) + 1)) * (w⁻¹ * w ^ (1 * (r + 1) + 1)) /
              (1 - q ^ (3 * (r + 1) + 1) * w) := by rw [hpow_q, hx_eq, hw_eq, hs_eq]
      _ = -x ^ (-3 : ℤ) * w⁻¹ *
            ((-1 : ℂ) ^ (r + 1) * q ^ (3 * (r + 1) * (r + 1 + 1) / 2) *
              x ^ (3 * (r + 1) + 1) * w ^ (1 * (r + 1) + 1) /
                (1 - q ^ (3 * (r + 1) + 1) * w)) := by ring
  have hM_fe : ∀ w : ℂ, w ≠ 0 → M (q ^ 3 * w) = -x ^ (-3 : ℤ) * w⁻¹ * M w := by
    intro w hw
    let eShift : ℤ ≃ ℤ := Equiv.addRight (-1 : ℤ)
    simp only [M, SM]
    rw [← tsum_mul_left]
    conv_rhs => rw [← eShift.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    change cM r * ((q ^ 3 * w)⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * (q ^ 3 * w)⁻¹) =
      -x ^ (-3 : ℤ) * w⁻¹ *
        (cM (r + -1) * (w⁻¹) ^ (1 * (r + -1) + 1) / (1 - q ^ (3 * (r + -1) + 1) * w⁻¹))
    dsimp only [cM]
    have hqexp : 3 * r * (r + 3) / 2 + 1 + (-3 * (r + 1)) = 3 * (r + -1) * (r + -1 + 3) / 2 + 1 := by
      have hdvd : (2 : ℤ) ∣ r * (r + 3) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 3), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
      have h3 : 3 * r * (r + 3) = 2 * (3 * r * (r + 3) / 2) := by
        have : (2 : ℤ) ∣ 3 * r * (r + 3) := by
          rcases hdvd with ⟨t, ht⟩; exact ⟨3 * t, by linarith⟩
        exact (Int.mul_ediv_cancel' this).symm
      have h2 : 3 * (r + -1) * (r + -1 + 3) = 2 * (3 * r * (r + 3) / 2 + (-3 * (r + 1))) := by
        linarith
      rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    have hpow_q : q ^ (3 * r * (r + 3) / 2 + 1) * ((q ^ 3)⁻¹) ^ (1 * r + 1) =
        q ^ (3 * (r + -1) * (r + -1 + 3) / 2 + 1) := by
      rw [inv_zpow, ← zpow_neg, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hqne, Nat.cast_ofNat,
        show (3 : ℤ) * -(1 * r + 1) = -3 * (r + 1) by ring, hqexp]
    have hden_eq : q ^ (3 * r + 1) * (q ^ 3 * w)⁻¹ = q ^ (3 * (r + -1) + 1) * w⁻¹ := by
      rw [mul_inv, ← mul_assoc, ← zpow_natCast q 3, ← zpow_neg, ← zpow_add₀ hqne, Nat.cast_ofNat]
      congr 2; ring
    have hx_eq : x ^ (-3 * r - 1) = x ^ (-3 : ℤ) * x ^ (-3 * (r + -1) - 1) := by
      rw [← zpow_add₀ hx0]; congr 1; ring
    have hw_eq : (w⁻¹) ^ (1 * r + 1) = w⁻¹ * (w⁻¹) ^ (1 * (r + -1) + 1) := by
      calc (w⁻¹) ^ (1 * r + 1)
          = (w⁻¹) ^ (1 + (1 * (r + -1) + 1)) := by congr 1; ring
        _ = w⁻¹ * (w⁻¹) ^ (1 * (r + -1) + 1) := by rw [zpow_add₀ (inv_ne_zero hw), zpow_one]
    have hs_eq : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r + -1)) := by
      rw [show r + -1 = r - 1 by ring, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    rw [hden_eq, mul_inv, mul_zpow]
    calc (-1 : ℂ) ^ r * q ^ (3 * r * (r + 3) / 2 + 1) * x ^ (-3 * r - 1) *
            (((q ^ 3)⁻¹) ^ (1 * r + 1) * (w⁻¹) ^ (1 * r + 1)) / (1 - q ^ (3 * (r + -1) + 1) * w⁻¹)
        = (-1 : ℂ) ^ r * (q ^ (3 * r * (r + 3) / 2 + 1) * ((q ^ 3)⁻¹) ^ (1 * r + 1)) *
            x ^ (-3 * r - 1) * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * (r + -1) + 1) * w⁻¹) := by ring
      _ = -((-1 : ℂ) ^ (r + -1)) * q ^ (3 * (r + -1) * (r + -1 + 3) / 2 + 1) *
            (x ^ (-3 : ℤ) * x ^ (-3 * (r + -1) - 1)) * (w⁻¹ * (w⁻¹) ^ (1 * (r + -1) + 1)) /
              (1 - q ^ (3 * (r + -1) + 1) * w⁻¹) := by rw [hpow_q, hx_eq, hw_eq, hs_eq]
      _ = -x ^ (-3 : ℤ) * w⁻¹ *
            ((-1 : ℂ) ^ (r + -1) * q ^ (3 * (r + -1) * (r + -1 + 3) / 2 + 1) *
              x ^ (-3 * (r + -1) - 1) * (w⁻¹) ^ (1 * (r + -1) + 1) /
                (1 - q ^ (3 * (r + -1) + 1) * w⁻¹)) := by ring
  have hF_fe_raw : ∀ w : ℂ, w ≠ 0 → F_raw (q ^ 3 * w) = -x ^ (-3 : ℤ) * w⁻¹ * F_raw w := by
    intro w hw
    simp only [F_raw, A_shift_q3 hq0 hq1 hx0 hw, hL_fe w hw, hM_fe w hw]; ring
  -- Holomorphy of `F_raw` on `ℂˣ \ P`
  have hF_diff_raw : DifferentiableOn ℂ F_raw ({(0 : ℂ)}ᶜ \ P) := by
    intro w hw
    have hw0 : w ≠ 0 := hw.1
    have hwP : ∀ k : ℤ, w ≠ q ^ k := fun k hk ↦ hw.2 ((hP_iff w).mpr ⟨k, hk⟩)
    have hA_d : DifferentiableAt ℂ (fun u ↦ A u x q) w := by
      have hd_jxz : DifferentiableAt ℂ (fun u ↦ j (x * u) q) w := by
        simpa only [pow_one] using (differentiableOn_j_mul_pow hq0 hq1 hx0 1).differentiableAt
          (isOpen_compl_singleton.mem_nhds hw0)
      have hd_jz3 : DifferentiableAt ℂ (fun u ↦ j u (q ^ 3)) w :=
        (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds hw0)
      have hd_jz : DifferentiableAt ℂ (fun u ↦ j u q) w :=
        (j_zeros hq0 hq1).1.differentiableAt (isOpen_compl_singleton.mem_nhds hw0)
      have hjw_ne : j w q ≠ 0 := fun h0 ↦ by
        obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hw0).mp h0
        exact hwP k hk
      exact (((differentiableAt_const _).mul hd_jxz).mul hd_jz3).div
        ((differentiableAt_const _).mul hd_jz) (mul_ne_zero hjx_ne hjw_ne)
    have hL_d : DifferentiableAt ℂ L w := (hL_diff w hw0 fun r h0 ↦ by
      have h1 : q ^ (3 * r + 1) * w = 1 := (sub_eq_zero.mp h0).symm
      exact hwP (-(3 * r + 1)) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right h1)).2
    have hM_d : DifferentiableAt ℂ M w := by
      have hSM_d : DifferentiableAt ℂ SM w⁻¹ := (hSM_diff w⁻¹ (inv_ne_zero hw0) fun r h0 ↦ by
        have h1 : q ^ (3 * r + 1) * w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        exact hwP (3 * r + 1) (eq_of_mul_inv_eq_one h1).symm).2
      exact hSM_d.comp w (differentiableAt_id.inv hw0)
    exact ((hA_d.add hL_d).add hM_d).differentiableWithinAt
  -- Residue cancellation at `z₀ ∈ {1, q, q⁻¹}`
  have hres_one : Tendsto (fun w : ℂ ↦ (w - 1) * F_raw w) (𝓝[≠] 1) (nhds 0) := by
    have hA_lim : Tendsto (fun w : ℂ ↦ (w - 1) * A w x q) (𝓝[≠] 1) (nhds 0) := by
      have hres_j := (residue_inv_j hq0 hq1 0 (b := 1) (m := 1) le_rfl le_rfl).2 (z₀ := 1) (k := 0)
        one_ne_zero (by simp)
      simp only [zpow_zero, one_mul, pow_one] at hres_j
      have hnum_c : ContinuousAt (fun w ↦ Jprod 1 q ^ 2 * j (x * w) q * j w (q ^ 3) / j x q) 1 := by
        have hd1 : DifferentiableAt ℂ (fun u ↦ j (x * u) q) 1 := by
          simpa only [pow_one] using (differentiableOn_j_mul_pow hq0 hq1 hx0 1).differentiableAt
            (isOpen_compl_singleton.mem_nhds one_ne_zero)
        have hd2 : DifferentiableAt ℂ (fun u ↦ j u (q ^ 3)) 1 :=
          (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds one_ne_zero)
        exact (((differentiableAt_const _).mul hd1).mul hd2 |>.div_const _).continuousAt
      have hj13 : j 1 (q ^ 3) = 0 := ((j_zeros hq30 hq31).2.1 one_ne_zero).mpr ⟨0, by simp⟩
      have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j
      simp only [hj13, mul_zero, zero_div, zero_mul] at hprod
      refine hprod.congr fun w ↦ ?_
      simp only [A]; ring
    have hL_c : ContinuousAt L 1 := (hL_diff 1 one_ne_zero fun r h0 ↦ by
      rw [mul_one] at h0
      have h1 : q ^ (3 * r + 1) = q ^ (0 : ℤ) := by rw [zpow_zero]; exact (sub_eq_zero.mp h0).symm
      have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).2.continuousAt
    have hM_c : ContinuousAt M 1 := by
      have hSM_c : ContinuousAt SM (1 : ℂ)⁻¹ := by
        rw [inv_one]
        exact (hSM_diff 1 one_ne_zero fun r h0 ↦ by
          rw [mul_one] at h0
          have h1 : q ^ (3 * r + 1) = q ^ (0 : ℤ) := by rw [zpow_zero]; exact (sub_eq_zero.mp h0).symm
          have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).2.continuousAt
      exact hSM_c.comp (continuousAt_inv₀ one_ne_zero)
    have h0 : Tendsto (fun w : ℂ ↦ w - 1) (𝓝[≠] 1) (nhds 0) := by
      have ht : Tendsto (fun w : ℂ ↦ w - 1) (𝓝 1) (nhds ((1 : ℂ) - 1)) :=
        tendsto_id.sub (tendsto_const_nhds (x := (1 : ℂ)))
      rw [sub_self] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hLM : Tendsto (fun w : ℂ ↦ (w - 1) * (L w + M w)) (𝓝[≠] 1) (nhds 0) := by
      have ht := h0.mul ((hL_c.tendsto.add hM_c.tendsto).mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at ht
      exact ht
    have htot := hA_lim.add hLM
    rw [add_zero] at htot
    refine htot.congr fun w ↦ by simp only [F_raw]; ring
  have hres_q : Tendsto (fun w : ℂ ↦ (w - q) * F_raw w) (𝓝[≠] q) (nhds 0) := by
    have hA_lim : Tendsto (fun w : ℂ ↦ (w - q) * A w x q) (𝓝[≠] q) (nhds (-q * x⁻¹)) := by
      have hres_j := (residue_inv_j hq0 hq1 0 (b := 1) (m := 1) le_rfl le_rfl).2 (z₀ := q) (k := 1)
        hqne (by simp)
      simp only [zpow_zero, one_mul, pow_one, show (1 : ℤ) + 1 = 2 by rfl,
        show ((1 : ℤ) - 1) / 2 = 0 by norm_num,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, Nat.cast_one] at hres_j
      have hnum_c : ContinuousAt (fun w ↦ Jprod 1 q ^ 2 * j (x * w) q * j w (q ^ 3) / j x q) q := by
        have hd1 : DifferentiableAt ℂ (fun u ↦ j (x * u) q) q := by
          simpa only [pow_one] using (differentiableOn_j_mul_pow hq0 hq1 hx0 1).differentiableAt
            (isOpen_compl_singleton.mem_nhds hqne)
        have hd2 : DifferentiableAt ℂ (fun u ↦ j u (q ^ 3)) q :=
          (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds hqne)
        exact (((differentiableAt_const _).mul hd1).mul hd2 |>.div_const _).continuousAt
      have hjxq : j (x * q) q = -x⁻¹ * j x q := by rw [mul_comm, j_mul_q hq0 hq1 hx0]
      have hjq3 : j q (q ^ 3) = Jprod 1 q := by
        have h := (J_rules hq0 hq1 1 le_rfl).1
        simpa only [J, mul_one, Nat.cast_one, zpow_one] using h.symm
      have hval : (Jprod 1 q ^ 2 * j (x * q) q * j q (q ^ 3) / j x q) * (q / Jprod 1 q ^ 3) =
          -q * x⁻¹ := by
        rw [hjxq, hjq3]; field_simp [hJ1_ne, hjx_ne]
      have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j
      rw [hval] at hprod
      refine hprod.congr fun w ↦ by simp only [A]; ring
    have hL_c : ContinuousAt L q := (hL_diff q hqne fun r h0 ↦ by
      have h1 : q ^ (3 * r + 2) = q ^ (0 : ℤ) := by
        rw [show 3 * r + 2 = (3 * r + 1) + 1 by ring, zpow_add_one₀ hqne, zpow_zero]
        exact (sub_eq_zero.mp h0).symm
      have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).2.continuousAt
    have hM_drop_c : ContinuousAt (fun w ↦ ∑' r : ℤ, if r = 0 then 0 else
        cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹)) q := by
      have h1 := (hSM_drop 0 q⁻¹ (inv_ne_zero hqne) fun r hr h0 ↦ by
        have h1 : q ^ (3 * r) = q ^ (0 : ℤ) := by
          rw [show (3 : ℤ) * r = (3 * r + 1) - 1 by ring, zpow_sub_one₀ hqne, zpow_zero]
          exact (sub_eq_zero.mp h0).symm
        have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).continuousAt
      exact h1.comp (continuousAt_inv₀ hqne)
    have h0 : Tendsto (fun w : ℂ ↦ w - q) (𝓝[≠] q) (nhds 0) := by
      have ht : Tendsto (fun w : ℂ ↦ w - q) (𝓝 q) (nhds (q - q)) :=
        tendsto_id.sub (tendsto_const_nhds (x := q))
      rw [sub_self] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have hL_lim : Tendsto (fun w : ℂ ↦ (w - q) * L w) (𝓝[≠] q) (nhds 0) := by
      have ht := h0.mul (hL_c.tendsto.mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at ht; exact ht
    have hM_lim : Tendsto (fun w : ℂ ↦ (w - q) * M w) (𝓝[≠] q) (nhds (q * x⁻¹)) := by
      have hM0 : Tendsto (fun w : ℂ ↦ (w - q) * (cM 0 * (w⁻¹) ^ (1 * (0 : ℤ) + 1) /
          (1 - q ^ (3 * (0 : ℤ) + 1) * w⁻¹))) (𝓝[≠] q) (nhds (q * x⁻¹)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hqne),
          self_mem_nhdsWithin] with w hw0 hwq
        have hw0' : w ≠ 0 := hw0
        have hwmq : w - q ≠ 0 := sub_ne_zero.mpr hwq
        have h1qw : 1 - q * w⁻¹ ≠ 0 := fun h0 ↦ hwq (by
          have h1 : q * w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact (eq_of_mul_inv_eq_one h1).symm)
        simp only [cM, mul_zero, zero_add, show (0 : ℤ) * 3 / 2 + 1 = 1 by norm_num,
          zpow_zero, one_mul, zpow_one, zero_sub, zpow_neg_one]
        field_simp [hw0', hwmq, h1qw]
      have hMrest : Tendsto (fun w : ℂ ↦ (w - q) * ∑' r : ℤ, if r = 0 then 0 else
          cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹)) (𝓝[≠] q) (nhds 0) := by
        have ht := h0.mul (hM_drop_c.tendsto.mono_left nhdsWithin_le_nhds)
        rw [zero_mul] at ht; exact ht
      have hsum := hM0.add hMrest
      rw [add_zero] at hsum
      obtain ⟨ε, hε, hb⟩ := hP_disc q hqne
      refine hsum.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q hε), self_mem_nhdsWithin] with w hwb hwq
      have hw0 : w ≠ 0 := (hb w hwb).1
      have hwP : ∀ k : ℤ, w ≠ q ^ k := fun k hk ↦ hwq ((hb w hwb).2 ((hP_iff w).mpr ⟨k, hk⟩))
      have hsM : Summable (fun r : ℤ ↦ cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹)) :=
        (hSM_diff w⁻¹ (inv_ne_zero hw0) fun r h0 ↦ by
          have h1 : q ^ (3 * r + 1) * w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact hwP (3 * r + 1) (eq_of_mul_inv_eq_one h1).symm).1
      have hsplit : M w = cM 0 * (w⁻¹) ^ (1 * (0 : ℤ) + 1) / (1 - q ^ (3 * (0 : ℤ) + 1) * w⁻¹) +
          ∑' r : ℤ, if r = 0 then 0 else
            cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹) := by
        simp only [M, SM]
        have hs0 : Summable (fun r : ℤ ↦ if r = 0 then
            cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹) else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by
            simp only [Finset.mem_singleton] at hr; simp only [hr, ↓reduceIte]
        have hs_rest : Summable (fun r : ℤ ↦ if r = 0 then 0 else
            cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹)) := by
          have hsub := hsM.sub hs0
          refine hsub.congr fun r ↦ by split_ifs <;> ring
        have hadd := hs0.tsum_add hs_rest
        have h0_val : (∑' r : ℤ, if r = 0 then
            cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹) else 0) =
            cM 0 * (w⁻¹) ^ (1 * (0 : ℤ) + 1) / (1 - q ^ (3 * (0 : ℤ) + 1) * w⁻¹) :=
          tsum_ite_eq (0 : ℤ) (fun r ↦ cM r * (w⁻¹) ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w⁻¹))
        rw [h0_val] at hadd
        rw [← hadd]
        refine tsum_congr fun r ↦ by split_ifs <;> ring
      rw [hsplit]; ring
    have htot := (hA_lim.add hL_lim).add hM_lim
    rw [add_zero, neg_mul, neg_add_cancel] at htot
    refine htot.congr fun w ↦ by simp only [F_raw]; ring
  have hres_qi : Tendsto (fun w : ℂ ↦ (w - q⁻¹) * F_raw w) (𝓝[≠] q⁻¹) (nhds 0) := by
    have hA_lim : Tendsto (fun w : ℂ ↦ (w - q⁻¹) * A w x q) (𝓝[≠] q⁻¹) (nhds (x / q ^ 2)) := by
      have hres_j := (residue_inv_j hq0 hq1 0 (b := 1) (m := 1) le_rfl le_rfl).2 (z₀ := q⁻¹) (k := -1)
        (inv_ne_zero hqne) (by simp [zpow_neg_one])
      simp only [zpow_zero, one_mul, pow_one, mul_one, neg_add_cancel,
        show (-1 : ℤ) * ((-1 : ℤ) - 1) / 2 = 1 by norm_num, zpow_one, Nat.cast_one] at hres_j
      rw [mul_inv_cancel₀ hqne] at hres_j
      have hnum_c : ContinuousAt (fun w ↦ Jprod 1 q ^ 2 * j (x * w) q * j w (q ^ 3) / j x q) q⁻¹ := by
        have hd1 : DifferentiableAt ℂ (fun u ↦ j (x * u) q) q⁻¹ := by
          simpa only [pow_one] using (differentiableOn_j_mul_pow hq0 hq1 hx0 1).differentiableAt
            (isOpen_compl_singleton.mem_nhds (inv_ne_zero hqne))
        have hd2 : DifferentiableAt ℂ (fun u ↦ j u (q ^ 3)) q⁻¹ :=
          (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hqne))
        exact (((differentiableAt_const _).mul hd1).mul hd2 |>.div_const _).continuousAt
      have hjxqi : j (x * q⁻¹) q = -(x / q) * j x q := by
        rw [← div_eq_mul_inv]; exact j_div_q hq0 hq1 hx0
      have hjqi3 : j q⁻¹ (q ^ 3) = -q⁻¹ * Jprod 1 q := by
        rw [j_inv hq30 hq31 hqne]
        have h := (J_rules hq0 hq1 1 le_rfl).1
        have hjq3 : j q (q ^ 3) = Jprod 1 q := by
          simpa only [J, mul_one, Nat.cast_one, zpow_one] using h.symm
        rw [hjq3]
      have hval : (Jprod 1 q ^ 2 * j (x * q⁻¹) q * j q⁻¹ (q ^ 3) / j x q) * (1 / Jprod 1 q ^ 3) =
          x / q ^ 2 := by
        rw [hjxqi, hjqi3]; field_simp [hJ1_ne, hjx_ne, hqne]
      have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j
      rw [hval] at hprod
      refine hprod.congr fun w ↦ by simp only [A]; ring
    have hM_c : ContinuousAt M q⁻¹ := by
      have hSM_c : ContinuousAt SM (q⁻¹)⁻¹ := by
        rw [inv_inv]
        exact (hSM_diff q hqne fun r h0 ↦ by
          have h1 : q ^ (3 * r + 2) = q ^ (0 : ℤ) := by
            rw [show 3 * r + 2 = (3 * r + 1) + 1 by ring, zpow_add_one₀ hqne, zpow_zero]
            exact (sub_eq_zero.mp h0).symm
          have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).2.continuousAt
      exact hSM_c.comp (continuousAt_inv₀ (inv_ne_zero hqne))
    have hL_drop_c : ContinuousAt (fun w ↦ ∑' r : ℤ, if r = 0 then 0 else
        cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w)) q⁻¹ :=
      (hL_drop 0 q⁻¹ (inv_ne_zero hqne) fun r hr h0 ↦ by
        have h1 : q ^ (3 * r) = q ^ (0 : ℤ) := by
          rw [show (3 : ℤ) * r = (3 * r + 1) - 1 by ring, zpow_sub_one₀ hqne, zpow_zero]
          exact (sub_eq_zero.mp h0).symm
        have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).continuousAt
    have h0 : Tendsto (fun w : ℂ ↦ w - q⁻¹) (𝓝[≠] q⁻¹) (nhds 0) := by
      have ht : Tendsto (fun w : ℂ ↦ w - q⁻¹) (𝓝 q⁻¹) (nhds (q⁻¹ - q⁻¹)) :=
        tendsto_id.sub (tendsto_const_nhds (x := q⁻¹))
      rw [sub_self] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have hM_lim : Tendsto (fun w : ℂ ↦ (w - q⁻¹) * M w) (𝓝[≠] q⁻¹) (nhds 0) := by
      have ht := h0.mul (hM_c.tendsto.mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at ht; exact ht
    have hL_lim : Tendsto (fun w : ℂ ↦ (w - q⁻¹) * L w) (𝓝[≠] q⁻¹) (nhds (-(x / q ^ 2))) := by
      have hL0 : Tendsto (fun w : ℂ ↦ (w - q⁻¹) * (cL 0 * w ^ (1 * (0 : ℤ) + 1) /
          (1 - q ^ (3 * (0 : ℤ) + 1) * w))) (𝓝[≠] q⁻¹) (nhds (-(x / q ^ 2))) := by
        have hlin : Tendsto (fun w : ℂ ↦ -x * w / q) (𝓝[≠] q⁻¹) (nhds (-x * q⁻¹ / q)) :=
          (((tendsto_const_nhds (x := -x)).mul tendsto_id).div_const q).mono_left nhdsWithin_le_nhds
        rw [show -x * q⁻¹ / q = -(x / q ^ 2) by field_simp [hqne]] at hlin
        refine hlin.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hwqi
        have h1qw : 1 - q * w ≠ 0 := fun h0 ↦ hwqi (by
          have h1 : q * w = 1 := (sub_eq_zero.mp h0).symm
          exact eq_inv_of_mul_eq_one_right h1)
        have h1wq : 1 - w * q ≠ 0 := by rwa [mul_comm]
        simp only [cL, mul_zero, zero_add, show (0 : ℤ) * 1 / 2 = 0 by norm_num,
          zpow_zero, one_mul, zpow_one]
        field_simp [hqne, h1qw, h1wq]
        ring
      have hLrest : Tendsto (fun w : ℂ ↦ (w - q⁻¹) * ∑' r : ℤ, if r = 0 then 0 else
          cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w)) (𝓝[≠] q⁻¹) (nhds 0) := by
        have ht := h0.mul (hL_drop_c.tendsto.mono_left nhdsWithin_le_nhds)
        rw [zero_mul] at ht; exact ht
      have hsum := hL0.add hLrest
      rw [add_zero] at hsum
      obtain ⟨ε, hε, hb⟩ := hP_disc q⁻¹ (inv_ne_zero hqne)
      refine hsum.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q⁻¹ hε), self_mem_nhdsWithin]
        with w hwb hwqi
      have hw0 : w ≠ 0 := (hb w hwb).1
      have hwP : ∀ k : ℤ, w ≠ q ^ k := fun k hk ↦ hwqi ((hb w hwb).2 ((hP_iff w).mpr ⟨k, hk⟩))
      have hsL : Summable (fun r : ℤ ↦ cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w)) :=
        (hL_diff w hw0 fun r h0 ↦ by
          have h1 : q ^ (3 * r + 1) * w = 1 := (sub_eq_zero.mp h0).symm
          exact hwP (-(3 * r + 1)) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right h1)).1
      have hsplit : L w = cL 0 * w ^ (1 * (0 : ℤ) + 1) / (1 - q ^ (3 * (0 : ℤ) + 1) * w) +
          ∑' r : ℤ, if r = 0 then 0 else
            cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w) := by
        simp only [L]
        have hs0 : Summable (fun r : ℤ ↦ if r = 0 then
            cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w) else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by
            simp only [Finset.mem_singleton] at hr; simp only [hr, ↓reduceIte]
        have hs_rest : Summable (fun r : ℤ ↦ if r = 0 then 0 else
            cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w)) := by
          have hsub := hsL.sub hs0
          refine hsub.congr fun r ↦ by split_ifs <;> ring
        have hadd := hs0.tsum_add hs_rest
        have h0_val : (∑' r : ℤ, if r = 0 then
            cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w) else 0) =
            cL 0 * w ^ (1 * (0 : ℤ) + 1) / (1 - q ^ (3 * (0 : ℤ) + 1) * w) :=
          tsum_ite_eq (0 : ℤ) (fun r ↦ cL r * w ^ (1 * r + 1) / (1 - q ^ (3 * r + 1) * w))
        rw [h0_val] at hadd
        rw [← hadd]
        refine tsum_congr fun r ↦ by split_ifs <;> ring
      rw [hsplit]; ring
    have htot := (hA_lim.add hL_lim).add hM_lim
    rw [add_neg_cancel, zero_add] at htot
    refine htot.congr fun w ↦ by simp only [F_raw]; ring
  -- Propagate residue zero to every `q^k ∈ P` via `q^3`-shifts
  have hres_all : ∀ w₀ ∈ P, w₀ ≠ 0 → Tendsto (fun w : ℂ ↦ (w - w₀) * F_raw w) (𝓝[≠] w₀) (nhds 0) := by
    intro w₀ hw₀ _
    obtain ⟨k, rfl⟩ := (hP_iff w₀).mp hw₀
    have hCne : -x ^ (-3 : ℤ) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ hx0)
    have hshift := fun {z₀ : ℂ} (hz₀ : z₀ ≠ 0) h0 m ↦
      tendsto_mul_zero_of_fe_shift (P := P) (F_raw := F_raw) (p := q ^ 3) (C := -x ^ (-3 : ℤ))
        (n := 1) hq3ne hCne hP_disc (fun w hw _ _ ↦ by
          simpa only [zpow_neg_one] using hF_fe_raw w hw) hz₀ h0 m
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hk : q ^ k = (q ^ 3) ^ (k / 3) * 1 := by
        rw [mul_one, ← zpow_natCast q 3, ← zpow_mul, Nat.cast_ofNat]; congr 1; omega
      rw [hk]; exact hshift one_ne_zero hres_one (k / 3)
    · have hk : q ^ k = (q ^ 3) ^ (k / 3) * q := by
        rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add_one₀ hqne, Nat.cast_ofNat]; congr 1; omega
      rw [hk]; exact hshift hqne hres_q (k / 3)
    · have hk : q ^ k = (q ^ 3) ^ (k / 3 + 1) * q⁻¹ := by
        rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_sub_one₀ hqne, Nat.cast_ofNat]; congr 1; omega
      rw [hk]; exact hshift (inv_ne_zero hqne) hres_qi (k / 3 + 1)
  -- Holomorphic extension `F` on `ℂˣ` satisfying `F(q³ w) = -x⁻³ w⁻¹ F(w)`
  obtain ⟨F, hF_diff, hF_eq⟩ := removable_extension_of_poles
    (fun z₀ _ hz₀ ↦ hP_disc z₀ hz₀) hP_closed hF_diff_raw hres_all
  have hF_fe : ∀ w : ℂ, w ≠ 0 → F (q ^ 3 * w) = -x ^ (-3 : ℤ) * w ^ (-(1 : ℕ) : ℤ) * F w := by
    have h := fe_shift_of_dense (P := P) (F := F) (F_raw := F_raw) (p := q ^ 3)
      (C := -x ^ (-3 : ℤ)) (n := 1) hq3ne hP_disc hF_diff hF_eq
      (fun w hw _ _ ↦ by simpa only [zpow_neg_one] using hF_fe_raw w hw)
    simpa only [Nat.cast_one] using h
  -- Apply `coef_functional_equation` with `q ↦ q³`, `n = 1`, `C = -x⁻³`
  have hcoef := (coef_functional_equation hq30 hq31 (neg_ne_zero.mpr (zpow_ne_zero _ hx0))
    (n := 1) le_rfl hF_diff hF_fe).2.1 z hz0
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, pow_one,
    neg_inv, neg_neg, zpow_neg, inv_inv, zpow_ofNat, pow_zero, mul_one] at hcoef
  -- Compute `laurentCoeff F 0 1 = g x q` on `‖w‖ = ρ := (‖q‖ + 1) / 2`
  set ρ : ℝ := (‖q‖ + 1) / 2
  have hρq : ‖q‖ < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ0 : 0 < ρ := lt_trans hq0 hρq
  have hF0_eq : laurentCoeff F 0 1 = g x q := by
    rw [laurentCoeff_indep_punctured hF_diff 0 one_pos hρ0]
    have hF_sphere : laurentCoeff F 0 ρ = laurentCoeff F_raw 0 ρ := by
      refine laurentCoeff_congr_sphere 0 hρ0 fun w hw ↦ ?_
      have hw0 : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hρ0)
      have hwP : w ∉ P := by
        intro hmem
        obtain ⟨k, rfl⟩ := (hP_iff w).mp hmem
        have hkn : ‖q‖ < ‖q‖ ^ k ∧ ‖q‖ ^ k < 1 := by
          rw [← norm_zpow, hw]; exact ⟨hρq, hρ1⟩
        rcases le_or_gt k 0 with hk | hk
        · have : (1 : ℝ) ≤ ‖q‖ ^ k := by
            simpa only [zpow_zero] using (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hk
          linarith
        · have : ‖q‖ ^ k ≤ ‖q‖ := by
            simpa only [zpow_one] using
              (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : (1 : ℤ) ≤ k)
          linarith
      exact hF_eq w hw0 hwP
    have hA_cont : ContinuousOn (fun w ↦ A w x q) (Metric.sphere (0 : ℂ) ρ) :=
      ((g_constant_term hq0 hq1 hx0 hxnot).1.continuousOn).mono fun w hw ↦ by
        simp only [Metric.mem_sphere, dist_zero_right] at hw
        exact ⟨hw.symm ▸ hρq, hw.symm ▸ hρ1⟩
    have hL_cont : ContinuousOn L (Metric.sphere (0 : ℂ) ρ) := by
      intro w hw
      simp only [Metric.mem_sphere, dist_zero_right] at hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hρ0)
      refine (hL_diff w hw0 fun r h0 ↦ ?_).2.continuousAt.continuousWithinAt
      have h1 : ‖q‖ ^ (3 * r + 1) * ρ = 1 := by
        have := congrArg norm (sub_eq_zero.mp h0).symm
        simpa only [norm_mul, norm_zpow, hw, norm_one, Nat.cast_ofNat] using this
      rcases le_or_gt 0 r with hr | hr
      · have hle : ‖q‖ ^ (3 * r + 1) ≤ ‖q‖ := by
          simpa only [zpow_one] using
            (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : (1 : ℤ) ≤ 3 * r + 1)
        nlinarith
      · have hge : ‖q‖ ^ (-2 : ℤ) ≤ ‖q‖ ^ (3 * r + 1) :=
          (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : 3 * r + 1 ≤ -2)
        have hq2 : ‖q‖ ^ (-2 : ℤ) * ρ > 1 := by
          rw [zpow_neg, zpow_ofNat, ← div_eq_inv_mul, gt_iff_lt, one_lt_div (pow_pos hq0 2)]
          nlinarith
        nlinarith
    have hM_cont : ContinuousOn M (Metric.sphere (0 : ℂ) ρ) := by
      intro w hw
      simp only [Metric.mem_sphere, dist_zero_right] at hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hρ0)
      have hSM_c : ContinuousAt SM w⁻¹ := (hSM_diff w⁻¹ (inv_ne_zero hw0) fun r h0 ↦ ?_).2.continuousAt
      · exact (hSM_c.comp (continuousAt_inv₀ hw0)).continuousWithinAt
      · have h1 : ‖q‖ ^ (3 * r + 1) / ρ = 1 := by
          have := congrArg norm (sub_eq_zero.mp h0).symm
          simpa only [norm_mul, norm_zpow, norm_inv, hw, norm_one, div_eq_mul_inv,
            Nat.cast_ofNat] using this
        rcases le_or_gt 0 r with hr | hr
        · have hle : ‖q‖ ^ (3 * r + 1) ≤ ‖q‖ := by
            simpa only [zpow_one] using
              (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : (1 : ℤ) ≤ 3 * r + 1)
          have : ‖q‖ ^ (3 * r + 1) / ρ < 1 := (div_lt_one hρ0).mpr (lt_of_le_of_lt hle hρq)
          linarith
        · have hge : ‖q‖ ^ (-2 : ℤ) ≤ ‖q‖ ^ (3 * r + 1) :=
            (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : 3 * r + 1 ≤ -2)
          have hq2 : 1 < ‖q‖ ^ (-2 : ℤ) / ρ := by
            rw [zpow_neg, zpow_ofNat, one_lt_div hρ0, inv_eq_one_div, lt_div_iff₀ (pow_pos hq0 2)]
            nlinarith
          have : 1 < ‖q‖ ^ (3 * r + 1) / ρ :=
            lt_of_lt_of_le hq2 (div_le_div_of_nonneg_right hge hρ0.le)
          linarith
    have hcL0 : laurentCoeff L 0 ρ = 0 := by
      refine hL_coeff hρ0 ?_ ?_ 0 fun r s hsg ↦ ?_
      · rw [zpow_one]; nlinarith
      · rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num, zpow_ofNat, div_lt_one hρ0]; nlinarith
      · rw [sg_eq_iff] at hsg; rcases hsg with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> omega
    have hcM0 : laurentCoeff M 0 ρ = 0 := by
      rw [laurentCoeff_comp_inv_radius SM 0 hρ0, neg_zero]
      refine hSM_coeff (inv_pos.mpr hρ0) ?_ ?_ 0 fun r s hsg ↦ ?_
      · rw [zpow_one, ← div_eq_mul_inv, div_lt_one hρ0]; exact hρq
      · rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num, zpow_ofNat, div_inv_eq_mul]; nlinarith
      · rw [sg_eq_iff] at hsg; rcases hsg with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> omega
    rw [hF_sphere]
    have hAL_cont : ContinuousOn (fun w ↦ A w x q + L w) (Metric.sphere (0 : ℂ) ρ) :=
      hA_cont.add hL_cont
    change laurentCoeff (fun w ↦ (A w x q + L w) + M w) 0 ρ = g x q
    rw [laurentCoeff_add hρ0 hAL_cont hM_cont 0,
      laurentCoeff_add hρ0 hA_cont hL_cont 0,
      (g_constant_term hq0 hq1 hx0 hxnot).2 hρq hρ1, hcL0, hcM0, add_zero, add_zero]
  have hzP : z ∉ P := fun h ↦ by obtain ⟨k, hk⟩ := (hP_iff z).mp h; exact hznot k hk
  rw [hF_eq z hz0 hzP, hF0_eq] at hcoef
  have hL_eq : L z = ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (3 * r * (r + 1) / 2) * x ^ (3 * r + 1) *
      z ^ (r + 1) / (1 - q ^ (3 * r + 1) * z) :=
    tsum_congr fun r ↦ by simp only [cL, one_mul]
  have hM_eq : M z = ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (3 * r * (r + 3) / 2 + 1) * x ^ (-3 * r - 1) *
      z ^ (-r - 1) / (1 - q ^ (3 * r + 1) * z⁻¹) :=
    tsum_congr fun r ↦ by
      simp only [cM, one_mul, inv_zpow, ← zpow_neg]
      congr 2; congr 1; ring
  simp only [F_raw, hL_eq, hM_eq] at hcoef
  linear_combination hcoef

end MockTheta.MockThetaConjectures.Hickerson
