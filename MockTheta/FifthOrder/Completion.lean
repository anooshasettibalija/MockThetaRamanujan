import Mathlib
import MockTheta.Kernel.FifthOrder
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Rab
import MockTheta.SeventhOrder.Defs
import MockTheta.SeventhOrder.Eval
import MockTheta.FifthOrder.BetaReduce
import MockTheta.FifthOrder.Indef
import MockTheta.MockThetaConjectures.Toolkit

/-!
# The completion identities for the fifth order vectors

Chapter 6 of the TeX: The Fifth Order Mock Theta Functions.
TeX sections: §6.6 The completion identities.

The inner unary theta functions `Ψ`, `Ψ₂`, `Φ₂` and their evaluations, the shift and reflection
identities for `R_{a, b}`, the identification of the inner positive-definite theta sums with `Ψ`, the
six-component vectors `F_{5,i}, H_{5,i}, G_{5,i}`, the `κ`-table, the phase ledger, and the completion
identities `F_{5,1} = H_{5,1} + G_{5,1}` and `F_{5,2} = H_{5,2} + G_{5,2}`.

## Main declarations
* `MockTheta.FifthOrder.Psi`, `MockTheta.FifthOrder.Psi2`, `MockTheta.FifthOrder.Phi2` — Definition `p5:def:Psi` (`Psi`
  is an alias of `MockTheta.SeventhOrder.innerPsi`).
* `MockTheta.FifthOrder.Psi_even` — Lemma `p5:lem:Psi`.
* `MockTheta.FifthOrder.Fifth.inner_theta` — Lemma `p5:lem:inner-is-Psi`.
* `MockTheta.FifthOrder.Psi2_eval`, `MockTheta.FifthOrder.Phi2_eval` — Lemma `p5:lem:Psi2-Phi2-eval`.
* `MockTheta.FifthOrder.R_periodic` — Lemma `p5:lem:R-relations`.
* `MockTheta.FifthOrder.Fifth.kappa_table` — Lemma `p5:lem:kappa-table`.
* `MockTheta.FifthOrder.Fifth.phase_ledger` — Lemma `p5:lem:phase-ledger`.
* `MockTheta.FifthOrder.Fifth.F51_eq`, `MockTheta.FifthOrder.Fifth.F52_eq` — Theorem `p5:thm:completion`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.6.1`, `6.6.2`, `6.6.4`,
`6.6.5`, `6.6.7`, `6.6.8`, `6.6.11`, `6.6.12`.
-/

namespace MockTheta.FifthOrder

open Complex Real Filter Topology
open MockTheta.LerchSums (Rab)

/-! ### Row 6.6.1 & Row 6.6.2: The inner unary theta `Ψ` (`p5:def:Psi`, `p5:lem:Psi`) -/

/-- Summand `(-1)^m e^{3πi (m + ν)² τ}` of `Ψ(ν; τ)`. -/
noncomputable def PsiTerm (ν : ℝ) (m : ℤ) (τ : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * cexp (3 * π * I * (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ)

/-- **Definition 6.6.1** (`p5:def:Psi`). Alias (`abbrev`) for `MockTheta.SeventhOrder.innerPsi`:
for `ν ∈ ℝ` and `τ ∈ ℍ`, `Ψ(ν; τ) = ∑_{m ∈ ℤ} (-1)^m e^{3πi (m + ν)² τ}`. -/
noncomputable abbrev Psi : ℝ → ℂ → ℂ := MockTheta.SeventhOrder.innerPsi

/-- Companion inner unary theta `Ψ₂(ν; τ) = ∑_{m ∈ ℤ} (-1)^m e^{2πi (m + ν)² τ}`
(`p5:def:Psi2-Phi2`). -/
noncomputable def Psi2 (ν : ℝ) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, (-1 : ℂ) ^ m * cexp (2 * π * I * (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ)

/-- Companion inner unary theta `Φ₂(ν; τ) = ∑_{m ∈ ℤ} e^{2πi (m + ν)² τ}`
(`p5:def:Psi2-Phi2`). -/
noncomputable def Phi2 (ν : ℝ) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, cexp (2 * π * I * (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ)

private lemma summable_gauss_shift5 (c : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + c) ^ 2 * T) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hT) 0
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (h0.mul_left (Real.exp (π * T * c ^ 2)))
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  have hsq : (n : ℝ) ^ 2 / 2 - c ^ 2 ≤ ((n : ℝ) + c) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) + 2 * c)]
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le hT.le)
  nlinarith

private lemma norm_PsiTerm_le (ν : ℝ) (m : ℤ) {τ : ℂ} {T : ℝ} (hT : T ≤ τ.im) :
    ‖PsiTerm ν m τ‖ ≤ Real.exp (-π * ((m : ℝ) + ν) ^ 2 * (3 * T)) := by
  rw [PsiTerm, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (3 * π * I * ((((m : ℝ) + ν : ℝ)) : ℂ) ^ 2 * τ).re
      = -(3 * π * ((m : ℝ) + ν) ^ 2 * τ.im) := by
    simp [pow_two]
  rw [hre]
  have := mul_le_mul_of_nonneg_left hT (mul_nonneg Real.pi_pos.le (sq_nonneg ((m : ℝ) + ν)))
  nlinarith

/-- **Lemma 6.6.2** (`p5:lem:Psi`). `Ψ` (= `MockTheta.SeventhOrder.innerPsi`) converges absolutely and
locally uniformly on `ℍ`, and vanishes whenever `ν ≡ 1/2 (mod 1)`. Parity `Ψ(-ν) = Ψ(ν)`,
anti-periodicity `Ψ(ν + 1) = -Ψ(ν)`, `Ψ(1/2) = 0`, and `Ψ(±1/6; τ) = MockTheta.LerchSums.eta τ` are
stated in `MockTheta.SeventhOrder.innerTheta_props` (row `5.6.2`) rather than restated here. -/
theorem Psi_even :
    (∀ (ν : ℝ) (τ : ℂ), 0 < τ.im → Summable (fun m : ℤ ↦ ‖PsiTerm ν m τ‖)) ∧
    (∀ ν : ℝ,
      TendstoLocallyUniformlyOn (fun (s : Finset ℤ) (τ : ℂ) ↦ ∑ m ∈ s, PsiTerm ν m τ)
        (Psi ν) atTop {τ : ℂ | 0 < τ.im}) ∧
    (∀ (k : ℤ) {τ : ℂ}, 0 < τ.im → Psi ((k : ℝ) + 1 / 2) τ = 0) := by
  refine ⟨fun ν τ hτ ↦ ?_, fun ν ↦ ?_, fun k τ hτ ↦ ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_PsiTerm_le ν m le_rfl) (summable_gauss_shift5 ν (by linarith))
  · refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun τ₀ hτ₀ ↦ ?_
    have hτ₀' : (0 : ℝ) < τ₀.im := hτ₀
    refine ⟨{τ : ℂ | τ₀.im / 2 < τ.im}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp; linarith)), ?_⟩
    exact tendstoUniformlyOn_tsum (f := fun m τ ↦ PsiTerm ν m τ)
      (summable_gauss_shift5 ν (by linarith : (0 : ℝ) < 3 * (τ₀.im / 2)))
      fun m τ hτ ↦ norm_PsiTerm_le ν m (le_of_lt hτ)
  · show MockTheta.SeventhOrder.innerPsi _ τ = 0
    obtain ⟨-, h1, hrefl, -, -, h2⟩ := MockTheta.SeventhOrder.innerTheta_props hτ
    have hpos : ∀ n : ℕ, MockTheta.SeventhOrder.innerPsi ((n : ℝ) + 1 / 2) τ = 0 := by
      intro n; induction n with
      | zero => simpa using h2
      | succ n ih =>
        have := h1 ((n : ℝ) + 1 / 2)
        rw [show (n : ℝ) + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at this
        rw [this, ih, neg_zero]
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hpos n
    · rcases n with _ | n
      · have e : ((-((0 : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
        rw [e, h2]
      · have e : ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2 = -((n : ℝ) + 1 / 2) := by push_cast; ring
        rw [e, hrefl, hpos n]

open MockTheta.BaileyChain (qPochhammerInf)

private lemma eta_poch' (τ : ℂ) :
    LerchSums.eta τ = cexp (2 * π * I * τ / 24) * qPochhammerInf (cexp (2 * π * I * τ))
      (cexp (2 * π * I * τ)) := by
  unfold LerchSums.eta qPochhammerInf
  congr 1; refine tprod_congr fun n ↦ ?_; rw [pow_succ']

private lemma jtp_exp (x : ℂ) (a b : ℕ) (n : ℤ) :
    (cexp x ^ a) ^ ((n * (n - 1) / 2).toNat) * (cexp x ^ b) ^ n =
      cexp (x * ((a * (n * (n - 1) / 2) + b * n : ℤ) : ℂ)) := by
  have hnonneg : 0 ≤ n * (n - 1) / 2 := by
    have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with hn | hn <;> nlinarith
    omega
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul,
    ← Complex.exp_add]
  congr 1
  have : (((n * (n - 1) / 2).toNat : ℕ) : ℂ) = ((n * (n - 1) / 2 : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
  rw [this]; push_cast; ring

private lemma half_mul_sub (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  exact Int.mul_ediv_cancel' hdvd

private lemma norm_exp_pi_lt {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : ((π : ℂ) * I * τ).re = -π * τ.im := by simp [Complex.mul_re]
  rw [hre]; nlinarith [Real.pi_pos]

/-! ### Row 6.6.5: Evaluations of `Ψ₂` and `Φ₂` (`p5:lem:Psi2-Phi2-eval`, items (1)–(4)) -/

/-- **Lemma 6.6.5** (`p5:lem:Psi2-Phi2-eval`), the `Ψ₂` part of item (1) and items (2), (3).
For `τ ∈ ℍ`:
(1) `Ψ₂(-ν) = Ψ₂(ν)`, `Ψ₂(ν + 1) = -Ψ₂(ν)`, hence `Ψ₂(ν; τ) = 0` whenever `ν ≡ 1/2 (mod 1)`;
(2) `Ψ₂(0; τ) = η(τ)² / η(2τ)`;
(3) `Ψ₂(1/4; τ) = η(τ/2) η(2τ) / η(τ)`. -/
theorem Psi2_eval {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ ν : ℝ, Psi2 (-ν) τ = Psi2 ν τ) ∧
    (∀ ν : ℝ, Psi2 (ν + 1) τ = -Psi2 ν τ) ∧
    (∀ k : ℤ, Psi2 ((k : ℝ) + 1 / 2) τ = 0) ∧
    Psi2 0 τ = LerchSums.eta τ ^ 2 / LerchSums.eta (2 * τ) ∧
    Psi2 (1 / 4) τ = LerchSums.eta (τ / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ := by
  have h3 : ∀ ν : ℝ, Psi2 (-ν) τ = Psi2 ν τ := by
    intro ν
    unfold Psi2
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply]
    have hsign : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
      rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
    have hsq : ((((-m : ℤ) : ℝ) + -ν : ℝ) : ℂ) ^ 2 = (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 := by
      push_cast; ring
    rw [hsign, hsq]
  have h2 : ∀ ν : ℝ, Psi2 (ν + 1) τ = -Psi2 ν τ := by
    intro ν
    unfold Psi2
    rw [← tsum_neg, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subRight_apply]
    have hsign : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    have harg : ((((m - 1 : ℤ) : ℝ) + (ν + 1) : ℝ) : ℂ) = (((m : ℝ) + ν : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsign, harg]; ring
  have hhalf : Psi2 (1 / 2) τ = 0 := by
    have ha : Psi2 (1 / 2) τ = -Psi2 (-(1 / 2)) τ := by
      have := h2 (-(1 / 2))
      rwa [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at this
    rw [h3] at ha
    have h2z : (2 : ℂ) * Psi2 (1 / 2) τ = 0 := by linear_combination ha
    exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
  have hk : ∀ k : ℤ, Psi2 ((k : ℝ) + 1 / 2) τ = 0 := by
    have hpos : ∀ n : ℕ, Psi2 ((n : ℝ) + 1 / 2) τ = 0 := by
      intro n; induction n with
      | zero => simpa using hhalf
      | succ n ih =>
        have := h2 ((n : ℝ) + 1 / 2)
        rw [show (n : ℝ) + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at this
        rw [this, ih, neg_zero]
    intro k
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hpos n
    · rcases n with _ | n
      · have e : ((-((0 : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
        rw [e, hhalf]
      · have e : ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2 = -((n : ℝ) + 1 / 2) := by
          push_cast; ring
        rw [e, h3, hpos n]
  -- products
  set p : ℂ := cexp (π * I * τ) with hpdef
  have hp : ‖p‖ < 1 := norm_exp_pi_lt hτ
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hpn : ∀ k : ℕ, 0 < k → ‖p ^ k‖ < 1 := fun k hk => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp hk.ne'
  have hp4 : ‖p ^ 4‖ < 1 := hpn 4 (by norm_num)
  have hp2 : ‖p ^ 2‖ < 1 := hpn 2 (by norm_num)
  have e1 : cexp (2 * π * I * τ) = p ^ 2 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp (2 * π * I * (2 * τ)) = p ^ 4 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : cexp (2 * π * I * (τ / 2)) = p := by
    rw [hpdef]; congr 1; ring
  have hP2 : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hp2
  have hP4 : qPochhammerInf (p ^ 4) (p ^ 4) ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hp4
  have hsplit2 : qPochhammerInf (p ^ 2) (p ^ 2) =
      qPochhammerInf (p ^ 2) (p ^ 4) * qPochhammerInf (p ^ 4) (p ^ 4) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp2, ← pow_mul, ← pow_add]
  refine ⟨h3, h2, hk, ?_, ?_⟩
  · -- Ψ₂(0) via JTP with Q = p⁴, z = p²
    have hjtp := MockTheta.BaileyChain.jacobiTripleProduct (q := p ^ 4) (z := p ^ 2)
      (pow_ne_zero 2 hp0) hp4
    rw [show p ^ 4 / p ^ 2 = p ^ 2 by field_simp] at hjtp
    have hsum : Psi2 0 τ =
        ∑' n : ℤ, (-1 : ℂ) ^ n * (p ^ 4) ^ ((n * (n - 1) / 2).toNat) * (p ^ 2) ^ n := by
      unfold Psi2
      refine tsum_congr fun n ↦ ?_
      rw [mul_assoc ((-1 : ℂ) ^ n), hpdef, jtp_exp]
      congr 2
      have := half_mul_sub n
      have hC : (2 : ℂ) * ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
        exact_mod_cast this
      push_cast
      linear_combination (-2 * π * I * τ) * hC
    rw [hsum, hjtp, eta_poch', eta_poch' (2 * τ), e1, e2, hsplit2]
    have hx : cexp (2 * π * I * (2 * τ) / 24) = cexp (2 * π * I * τ / 24) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hx]
    have : cexp (2 * π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  · -- Ψ₂(1/4) via JTP with Q = p⁴, z = p³
    have hjtp := MockTheta.BaileyChain.jacobiTripleProduct (q := p ^ 4) (z := p ^ 3)
      (pow_ne_zero 3 hp0) hp4
    rw [show p ^ 4 / p ^ 3 = p ^ 1 by field_simp] at hjtp
    have hsum : Psi2 (1 / 4) τ = cexp (π * I * τ / 8) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * (p ^ 4) ^ ((n * (n - 1) / 2).toNat) * (p ^ 3) ^ n := by
      unfold Psi2
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [mul_assoc ((-1 : ℂ) ^ n), hpdef, jtp_exp, mul_left_comm, ← Complex.exp_add]
      congr 2
      have := half_mul_sub n
      have hC : (2 : ℂ) * ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
        exact_mod_cast this
      push_cast
      linear_combination (-2 * π * I * τ) * hC
    have hsplit1 : qPochhammerInf p p = qPochhammerInf p (p ^ 4) * qPochhammerInf (p ^ 3) (p ^ 4) *
        qPochhammerInf (p ^ 2) (p ^ 2) := by
      rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp, MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp2,
        ← pow_mul, show p * p = p ^ 2 by ring, show p ^ 2 * p = p ^ 3 by ring]
    rw [hsum, hjtp, eta_poch' (τ / 2), eta_poch' (2 * τ), eta_poch' τ, e1, e2, e3, hsplit1]
    have hx : cexp (π * I * τ / 8) * cexp (2 * π * I * τ / 24) =
        cexp (2 * π * I * (τ / 2) / 24) * cexp (2 * π * I * (2 * τ) / 24) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have : cexp (2 * π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
    rw [pow_one, eq_div_iff (mul_ne_zero this hP2)]
    linear_combination (qPochhammerInf (p ^ 3) (p ^ 4) * qPochhammerInf p (p ^ 4) *
      qPochhammerInf (p ^ 4) (p ^ 4) * qPochhammerInf (p ^ 2) (p ^ 2)) * hx

/-- **Lemma 6.6.5** (`p5:lem:Psi2-Phi2-eval`), the `Φ₂` part of item (1) and item (4).
For `τ ∈ ℍ`, with `ζ₄₈ = e^{2πi/48}`:
(1) `Φ₂(-ν) = Φ₂(ν)` and `Φ₂(ν + 1) = Φ₂(ν)`;
(4) `Φ₂(1/4; τ) = ζ₄₈⁻¹ η((τ + 1)/2) η(2τ) / η(τ)`.
Item (5) of the lemma (`η(τ/2) η((τ+1)/2) η(2τ) = ζ₄₈ η(τ)³`, tex name `eta_triple`) is not part
of this row. -/
theorem Phi2_eval {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ ν : ℝ, Phi2 (-ν) τ = Phi2 ν τ) ∧
    (∀ ν : ℝ, Phi2 (ν + 1) τ = Phi2 ν τ) ∧
    Phi2 (1 / 4) τ =
      (MockTheta.SeventhOrder.zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ := by
  have h3 : ∀ ν : ℝ, Phi2 (-ν) τ = Phi2 ν τ := by
    intro ν
    unfold Phi2
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply]
    have hsq : ((((-m : ℤ) : ℝ) + -ν : ℝ) : ℂ) ^ 2 = (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 := by
      push_cast; ring
    rw [hsq]
  have h2 : ∀ ν : ℝ, Phi2 (ν + 1) τ = Phi2 ν τ := by
    intro ν
    unfold Phi2
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subRight_apply]
    have harg : ((((m - 1 : ℤ) : ℝ) + (ν + 1) : ℝ) : ℂ) = (((m : ℝ) + ν : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]
  refine ⟨h3, h2, ?_⟩
  set p : ℂ := cexp (π * I * τ) with hpdef
  have hp : ‖p‖ < 1 := norm_exp_pi_lt hτ
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hpn : ∀ k : ℕ, 0 < k → ‖p ^ k‖ < 1 := fun k hk => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp hk.ne'
  have hp4 : ‖p ^ 4‖ < 1 := hpn 4 (by norm_num)
  have hp2 : ‖p ^ 2‖ < 1 := hpn 2 (by norm_num)
  have hnp : ‖-p‖ < 1 := by rw [norm_neg]; exact hp
  have e1 : cexp (2 * π * I * τ) = p ^ 2 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp (2 * π * I * (2 * τ)) = p ^ 4 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : cexp (2 * π * I * ((τ + 1) / 2)) = -p := by
    rw [hpdef, show 2 * π * I * ((τ + 1) / 2) = π * I * τ + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have hP2 : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hp2
  have hz3 : -p ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hp0)
  have hjtp := MockTheta.BaileyChain.jacobiTripleProduct (q := p ^ 4) (z := -p ^ 3) hz3 hp4
  rw [show p ^ 4 / -p ^ 3 = -p by field_simp] at hjtp
  have hsum : Phi2 (1 / 4) τ = cexp (π * I * τ / 8) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * (p ^ 4) ^ ((n * (n - 1) / 2).toNat) * (-p ^ 3) ^ n := by
    unfold Phi2
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hneg : (-p ^ 3) ^ n = (-1 : ℂ) ^ n * (p ^ 3) ^ n := by
      rw [neg_eq_neg_one_mul, mul_zpow]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_zpow]; norm_num
    rw [hneg, show (-1 : ℂ) ^ n * (p ^ 4) ^ ((n * (n - 1) / 2).toNat) * ((-1 : ℂ) ^ n * (p ^ 3) ^ n)
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          ((p ^ 4) ^ ((n * (n - 1) / 2).toNat) * (p ^ 3) ^ n) by ring,
      hsq, one_mul, hpdef, jtp_exp, ← Complex.exp_add]
    congr 1
    have := half_mul_sub n
    have hC : (2 : ℂ) * ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
      exact_mod_cast this
    push_cast
    linear_combination (-2 * π * I * τ) * hC
  have hsplit1 : qPochhammerInf (-p) (-p) = qPochhammerInf (-p) (p ^ 4) *
      qPochhammerInf (-p ^ 3) (p ^ 4) * qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hnp, neg_sq, show -p * -p = p ^ 2 by ring,
      MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp2, ← pow_mul,
      show p ^ 2 * -p = -p ^ 3 by ring]
  rw [hsum, hjtp, eta_poch' ((τ + 1) / 2), eta_poch' (2 * τ), eta_poch' τ, e1, e2, e3, hsplit1]
  have hx : cexp (π * I * τ / 8) * cexp (2 * π * I * τ / 24) =
      (MockTheta.SeventhOrder.zeta 48)⁻¹ * cexp (2 * π * I * ((τ + 1) / 2) / 24) *
        cexp (2 * π * I * (2 * τ) / 24) := by
    rw [MockTheta.SeventhOrder.zeta, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have : cexp (2 * π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [eq_div_iff (mul_ne_zero this hP2)]
  linear_combination (qPochhammerInf (-p ^ 3) (p ^ 4) * qPochhammerInf (-p) (p ^ 4) *
    qPochhammerInf (p ^ 4) (p ^ 4) * qPochhammerInf (p ^ 2) (p ^ 2)) * hx

/-! ### Row 6.6.7: Shift and reflection relations for `R_{a, b}` (`p5:lem:R-relations`) -/

private lemma RabTerm_neg (a b : ℝ) (n : ℤ) (τ : ℂ) :
    LerchSums.RabTerm (-a) b (-n) τ = -LerchSums.RabTerm a (-b) n τ := by
  unfold LerchSums.RabTerm
  have e : ((-n : ℤ) : ℝ) + -a = -((n : ℝ) + a) := by push_cast; ring
  rw [e, Real.sign_neg, neg_sq]
  push_cast
  ring_nf

/-- **Lemma 6.6.7** (`p5:lem:R-relations`). For all `a, b ∈ ℝ`, `n ∈ ℤ`, and `τ ∈ ℍ`:
1. `R_{a + 1, b}(τ) = R_{a, b}(τ)`;
2. `R_{a, b + n}(τ) = e^{-2πi a n} R_{a, b}(τ)`;
3. `R_{-a, -b}(τ) = -R_{a, b}(τ)` and `R_{-a, b}(τ) = -R_{a, -b}(τ)`. -/
theorem R_periodic (a b : ℝ) (n : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Rab (a + 1) b τ = Rab a b τ ∧
    Rab a (b + (n : ℝ)) τ = cexp (-2 * π * I * (a : ℂ) * (n : ℂ)) * Rab a b τ ∧
    Rab (-a) (-b) τ = -Rab a b τ ∧
    Rab (-a) b τ = -Rab a (-b) τ := by
  have hneg : ∀ b' : ℝ, Rab (-a) b' τ = -Rab a (-b') τ := by
    intro b'
    unfold Rab
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
    exact tsum_congr fun m ↦ RabTerm_neg a b' m τ
  refine ⟨?_, ?_, ?_, hneg b⟩
  · unfold Rab
    conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    unfold LerchSums.RabTerm
    have e : ((m : ℝ) + (a + 1)) = (((Equiv.addRight (1 : ℤ)) m : ℤ) : ℝ) + a := by
      simp only [Equiv.coe_addRight]; push_cast; ring
    rw [e]
  · unfold Rab
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    unfold LerchSums.RabTerm
    rw [mul_left_comm]
    congr 1
    have h1 : cexp (((-(m * n) : ℤ) : ℂ) * (2 * π * I)) = 1 := Complex.exp_int_mul_two_pi_mul_I _
    rw [← Complex.exp_add, ← mul_one (cexp (_ + _)), ← h1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [hneg, neg_neg]

namespace Fifth

open MockTheta.SeventhOrder (zeta)
open MockTheta.SeventeenFunctions.Fifth (f0 f1 F0 F1 psi0 psi1 phi0 phi1)

/-! ### Vector data and definitions `F_{5,i}, H_{5,i}, G_{5,i}` (`p5:def:F51-F52`) -/

/-- The characteristic vector `a_j` (`j : Fin 6`) for family `i : Fin 2` (`0 ↦ A₁`, `1 ↦ A₂`). -/
noncomputable def dataA : Fin 2 → Fin 6 → (Fin 2 → ℝ)
  | 0, 0 => ![1 / 10, 0]
  | 0, 1 => ![3 / 10, 0]
  | 0, 2 => ![1 / 5, 1 / 4]
  | 0, 3 => ![2 / 5, 1 / 4]
  | 0, 4 => ![1 / 5, 1 / 4]
  | 0, 5 => ![2 / 5, 1 / 4]
  | 1, 0 => ![1 / 10, 1 / 6]
  | 1, 1 => ![3 / 10, 1 / 6]
  | 1, 2 => ![1 / 5, 1 / 6]
  | 1, 3 => ![2 / 5, 1 / 6]
  | 1, 4 => ![1 / 5, 1 / 6]
  | 1, 5 => ![2 / 5, 1 / 6]

/-- The characteristic vector `b_j` (`j : Fin 6`) for family `i : Fin 2` (`0 ↦ A₁`, `1 ↦ A₂`). -/
noncomputable def dataB : Fin 2 → Fin 6 → (Fin 2 → ℝ)
  | 0, 0 => ![0, 1 / 4]
  | 0, 1 => ![0, 1 / 4]
  | 0, 2 => ![1 / 2, 1]
  | 0, 3 => ![1 / 2, 2]
  | 0, 4 => ![0, 1 / 4]
  | 0, 5 => ![0, 1 / 4]
  | 1, 0 => ![0, 1 / 6]
  | 1, 1 => ![0, 1 / 6]
  | 1, 2 => ![1 / 10, 1 / 6]
  | 1, 3 => ![1 / 10, 1 / 6]
  | 1, 4 => ![0, 1 / 6]
  | 1, 5 => ![0, 1 / 6]

/-- The multiplier `m_{i, j}(τ)` in front of `ϑ^{(i)}_{a_j, b_j}(τ)` in `H_{5, i}`
(`p5:def:F51-F52`). -/
noncomputable def multPref : Fin 2 → Fin 6 → ℂ → ℂ
  | 0, 0, τ => 1 / (2 * LerchSums.eta τ)
  | 0, 1, τ => 1 / (2 * LerchSums.eta τ)
  | 0, 2, τ => 1 / (2 * LerchSums.eta τ)
  | 0, 3, τ => 1 / (2 * LerchSums.eta τ)
  | 0, 4, τ => zeta 8 / (2 * LerchSums.eta τ)
  | 0, 5, τ => zeta 8 / (2 * LerchSums.eta τ)
  | 1, 0, τ => zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2
  | 1, 1, τ => zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2
  | 1, 2, τ => zeta 60 ^ (-1 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2)
  | 1, 3, τ => zeta 60 ^ (-7 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2)
  | 1, 4, τ => zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2)
  | 1, 5, τ => zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2)

/-- Cone vector `c^{(i)}_k` indexed by `cIdx : Fin 2` (`0 ↦ c₁`, `1 ↦ c₂`). -/
def cVec (i : Fin 2) : Fin 2 → (Fin 2 → ℝ)
  | 0 => cVec1 i
  | 1 => cVec2 i

/-- Generator `g` of `⟨c⟩^⊥_ℤ`: `(1, 1)` for `c₁` (`cIdx = 0`) and `(1, -1)` for `c₂`
(`cIdx = 1`). -/
def perpGen : Fin 2 → (Fin 2 → ℝ)
  | 0 => ![1, 1]
  | 1 => ![1, -1]

/-- First holomorphic fifth-order vector `F_{5, 1}(τ)` (`p5:def:F51-F52`). -/
noncomputable def F51 (τ : ℂ) : Fin 6 → ℂ :=
  let q : ℂ := cexp (2 * π * I * τ)
  let p : ℂ := cexp (π * I * τ)
  ![cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * f0 q,
    cexp (2 * π * I * (11 / 60 : ℂ) * τ) * f1 q,
    cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * (-1 + F0 p),
    cexp (2 * π * I * (71 / 240 : ℂ) * τ) * F1 p,
    cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * (-1 + F0 (-p)),
    cexp (2 * π * I * (71 / 240 : ℂ) * τ) * F1 (-p)]

/-- Second holomorphic fifth-order vector `F_{5, 2}(τ)` (`p5:def:F51-F52`). -/
noncomputable def F52 (τ : ℂ) : Fin 6 → ℂ :=
  let q : ℂ := cexp (2 * π * I * τ)
  let p : ℂ := cexp (π * I * τ)
  ![2 * cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * psi0 q,
    2 * cexp (2 * π * I * (11 / 60 : ℂ) * τ) * psi1 q,
    cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * phi0 (-p),
    -cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * phi1 (-p),
    cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * phi0 p,
    cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * phi1 p]

/-- First completed fifth-order vector `H_{5, 1}(τ)` (`p5:def:F51-F52`). -/
noncomputable def H51 (τ : ℂ) : Fin 6 → ℂ :=
  fun j ↦ multPref 0 j τ * vth5 0 (dataA 0 j) (dataB 0 j) τ

/-- Second completed fifth-order vector `H_{5, 2}(τ)` (`p5:def:F51-F52`). -/
noncomputable def H52 (τ : ℂ) : Fin 6 → ℂ :=
  fun j ↦ multPref 1 j τ * vth5 1 (dataA 1 j) (dataB 1 j) τ

/-- Non-holomorphic correction vector `G_{5, 1}(τ)` (`p5:def:F51-F52`). -/
noncomputable def G51 (τ : ℂ) : Fin 6 → ℂ :=
  (1 / 2 : ℂ) •
    ![2 * zeta 12 * Rab (1 / 30) (5 / 2) (30 * τ) +
        2 * zeta 12 ^ (-1 : ℤ) * Rab (11 / 30) (5 / 2) (30 * τ),
      2 * zeta 12 * Rab (13 / 30) (5 / 2) (30 * τ) +
        2 * zeta 12 ^ (-1 : ℤ) * Rab (23 / 30) (5 / 2) (30 * τ),
      -Rab (19 / 60) 0 (30 * τ) - Rab (29 / 60) 0 (30 * τ) +
        Rab (49 / 60) 0 (30 * τ) + Rab (59 / 60) 0 (30 * τ),
      -Rab (13 / 60) 0 (30 * τ) - Rab (23 / 60) 0 (30 * τ) +
        Rab (43 / 60) 0 (30 * τ) + Rab (53 / 60) 0 (30 * τ),
      zeta 24 ^ (-5 : ℤ) * Rab (19 / 60) (5 / 2) (30 * τ) +
        zeta 24 ^ (5 : ℤ) * Rab (29 / 60) (5 / 2) (30 * τ) +
        zeta 24 * Rab (49 / 60) (5 / 2) (30 * τ) +
        zeta 24 ^ (-1 : ℤ) * Rab (59 / 60) (5 / 2) (30 * τ),
      zeta 24 * Rab (13 / 60) (5 / 2) (30 * τ) +
        zeta 24 ^ (-1 : ℤ) * Rab (23 / 60) (5 / 2) (30 * τ) +
        zeta 24 ^ (-5 : ℤ) * Rab (43 / 60) (5 / 2) (30 * τ) +
        zeta 24 ^ (5 : ℤ) * Rab (53 / 60) (5 / 2) (30 * τ)]

/-- Second non-holomorphic correction vector `G_{5, 2} := -G_{5, 1}` (`p5:def:F51-F52`). -/
noncomputable def G52 (τ : ℂ) : Fin 6 → ℂ :=
  -G51 τ

/-- Inner positive-definite theta sum `Ξ_{μ₀}(τ)` of Proposition 6.5.1 for family `i`, cone
vector `c`, representative `μ₀`, and second characteristic `b`. -/
noncomputable def innerXi (i : Fin 2) (c μ₀ b : Fin 2 → ℝ) (τ : ℂ) : ℂ :=
  let μ₀Perp : Fin 2 → ℝ := μ₀ - (B5 i c μ₀ / (2 * Q5 i c)) • c
  let bPerp : Fin 2 → ℝ := b - (B5 i c b / (2 * Q5 i c)) • c
  ∑' ξ : {ξ : Fin 2 → ℤ // B5 i c (fun k ↦ (ξ k : ℝ)) = 0},
    let α : Fin 2 → ℝ := μ₀Perp + fun k ↦ (ξ.1 k : ℝ)
    cexp (2 * π * I * (Q5 i α : ℂ) * τ + 2 * π * I * (B5 i α bPerp : ℂ))

/-! ### Row 6.6.8: The `κ`-table (`p5:lem:kappa-table`) -/

/-- Second index `s = -B_i(c, b)` tabulated in Lemma 6.6.8 for all 24 triples `(i, j, cIdx)`. -/
noncomputable def secondIdx : Fin 2 → Fin 6 → Fin 2 → ℝ
  | 0, 0, _ => 5 / 2
  | 0, 1, _ => 5 / 2
  | 0, 2, 0 => 5
  | 0, 2, 1 => 15
  | 0, 3, 0 => 15
  | 0, 3, 1 => 25
  | 0, 4, _ => 5 / 2
  | 0, 5, _ => 5 / 2
  | 1, 0, _ => 5 / 2
  | 1, 1, _ => 5 / 2
  | 1, 2, 0 => 1
  | 1, 2, 1 => 4
  | 1, 3, 0 => 1
  | 1, 3, 1 => 4
  | 1, 4, _ => 5 / 2
  | 1, 5, _ => 5 / 2

/-- Tabulated pairs `(κ, λ mod 1)` (with `λ ∈ [0, 1)`) for all 24 triples `(i, j, cIdx)` of
Lemma 6.6.8 (60 lines total: 36 for `A₁` and 24 for `A₂`). -/
noncomputable def kappaList : Fin 2 → Fin 6 → Fin 2 → List (ℝ × ℝ)
  | 0, 0, 0 => [(9 / 30, 1 / 2), (19 / 30, 5 / 6), (29 / 30, 1 / 6)]
  | 0, 0, 1 => [(1 / 30, 1 / 6), (11 / 30, 5 / 6), (21 / 30, 1 / 2)]
  | 0, 1, 0 => [(7 / 30, 5 / 6), (17 / 30, 1 / 6), (27 / 30, 1 / 2)]
  | 0, 1, 1 => [(3 / 30, 1 / 2), (13 / 30, 1 / 6), (23 / 30, 5 / 6)]
  | 0, 2, 0 => [(1 / 60, 1 / 6), (21 / 60, 1 / 2), (41 / 60, 5 / 6)]
  | 0, 2, 1 => [(9 / 60, 1 / 2), (29 / 60, 1 / 6), (49 / 60, 5 / 6)]
  | 0, 3, 0 => [(17 / 60, 5 / 6), (37 / 60, 1 / 6), (57 / 60, 1 / 2)]
  | 0, 3, 1 => [(13 / 60, 5 / 6), (33 / 60, 1 / 2), (53 / 60, 1 / 6)]
  | 0, 4, 0 => [(1 / 60, 1 / 6), (21 / 60, 1 / 2), (41 / 60, 5 / 6)]
  | 0, 4, 1 => [(9 / 60, 1 / 2), (29 / 60, 1 / 6), (49 / 60, 5 / 6)]
  | 0, 5, 0 => [(17 / 60, 5 / 6), (37 / 60, 1 / 6), (57 / 60, 1 / 2)]
  | 0, 5, 1 => [(13 / 60, 5 / 6), (33 / 60, 1 / 2), (53 / 60, 1 / 6)]
  | 1, 0, 0 => [(1 / 30, 0), (16 / 30, 1 / 2)]
  | 1, 0, 1 => [(4 / 30, 1 / 2), (19 / 30, 0)]
  | 1, 1, 0 => [(13 / 30, 0), (28 / 30, 1 / 2)]
  | 1, 1, 1 => [(7 / 30, 0), (22 / 30, 1 / 2)]
  | 1, 2, 0 => [(29 / 60, 3 / 4), (59 / 60, 1 / 4)]
  | 1, 2, 1 => [(11 / 60, 3 / 4), (41 / 60, 1 / 4)]
  | 1, 3, 0 => [(23 / 60, 1 / 4), (53 / 60, 3 / 4)]
  | 1, 3, 1 => [(17 / 60, 1 / 4), (47 / 60, 3 / 4)]
  | 1, 4, 0 => [(29 / 60, 3 / 4), (59 / 60, 1 / 4)]
  | 1, 4, 1 => [(11 / 60, 3 / 4), (41 / 60, 1 / 4)]
  | 1, 5, 0 => [(23 / 60, 1 / 4), (53 / 60, 3 / 4)]
  | 1, 5, 1 => [(17 / 60, 1 / 4), (47 / 60, 3 / 4)]

section KappaProof

open Matrix
open MockTheta.IndefiniteTheta (quadForm bilinForm)

/-! ### Proof of row 6.6.8 (`p5:lem:kappa-table`) -/

/-- Strip representatives: with `κ(x) = σ (x₀ - e x₁)` and `B(c, x) = 0 ↔ x₀ = e x₁`, the vectors
`a + (d, 0)` (`d ∈ S`, the integers with `0 ≤ κ < 1`) represent the strip in `a + ℤ²` modulo
`⟨c⟩^⊥_ℤ`, uniquely. -/
private lemma strip_rep (κ Bc : (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ) (σ : ℝ) (e : ℤ)
    (hκ : ∀ x, κ x = σ * (x 0 - e * x 1))
    (hB : ∀ x, Bc x = 0 ↔ x 0 = e * x 1)
    (S : Finset ℤ)
    (hS : ∀ d : ℤ, d ∈ S ↔ (0 ≤ κ (a + ![(d : ℝ), 0]) ∧ κ (a + ![(d : ℝ), 0]) < 1)) :
    (∀ μ₀ ∈ S.image (fun d : ℤ ↦ a + ![(d : ℝ), 0]),
        (∃ n : Fin 2 → ℤ, μ₀ = a + fun k ↦ (n k : ℝ)) ∧ 0 ≤ κ μ₀ ∧ κ μ₀ < 1) ∧
    (∀ n : Fin 2 → ℤ,
        let μ : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ)
        0 ≤ κ μ → κ μ < 1 →
        ∃! p : {μ₀ // μ₀ ∈ S.image (fun d : ℤ ↦ a + ![(d : ℝ), 0])} ×
            {ξ : Fin 2 → ℤ // Bc (fun k ↦ (ξ k : ℝ)) = 0},
          μ = p.1.1 + fun k ↦ (p.2.1 k : ℝ)) ∧
    (S.image (fun d : ℤ ↦ a + ![(d : ℝ), 0])).card = S.card := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ₀ hμ
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hμ
    exact ⟨⟨![d, 0], by funext k; fin_cases k <;> simp⟩, (hS d).1 hd⟩
  · intro n μ h0 h1
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = n 0 - e * n 1 := ⟨_, rfl⟩
    have hκμ : κ μ = κ (a + ![(d : ℝ), 0]) := by
      rw [hκ, hκ, hd]
      simp only [μ, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    have hdS : d ∈ S := (hS d).2 ⟨hκμ ▸ h0, hκμ ▸ h1⟩
    have hmem : a + ![(d : ℝ), 0] ∈ S.image (fun d : ℤ ↦ a + ![(d : ℝ), 0]) :=
      Finset.mem_image.2 ⟨d, hdS, rfl⟩
    have hξ : Bc (fun k ↦ ((![e * n 1, n 1] k : ℤ) : ℝ)) = 0 := (hB _).2 (by simp)
    refine ⟨(⟨_, hmem⟩, ⟨![e * n 1, n 1], hξ⟩), ?_, ?_⟩
    · funext k; fin_cases k <;> simp [μ, hd, Matrix.vecHead, Matrix.vecTail] <;> ring
    · rintro ⟨⟨μ₀, hμ₀⟩, ⟨ξ, hξ'⟩⟩ heq
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hμ₀
      have h0' := congrFun heq 0
      have h1' := congrFun heq 1
      have hb := (hB _).1 hξ'
      simp [μ, Matrix.vecHead, Matrix.vecTail] at h0' h1' hb
      have i1 : ξ 1 = n 1 := by omega
      have ib : ξ 0 = e * ξ 1 := by exact_mod_cast hb
      have i0 : n 0 = d' + ξ 0 := by
        have : (n 0 : ℝ) = d' + ξ 0 := by linarith
        exact_mod_cast this
      have hdd : d' = d := by rw [hd, i0, ib, i1]; ring
      subst hdd
      refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
      funext k; fin_cases k <;> simp [ib, i1]
  · refine Finset.card_image_of_injective _ fun d d' h ↦ ?_
    have := congrFun h 0
    simpa using this

private lemma kappa_form (i : Fin 2) (cIdx : Fin 2) :
    ∀ x : Fin 2 → ℝ, B5 i (cVec i cIdx) x / (2 * Q5 i (cVec i cIdx)) =
      (if i = 0 then (if cIdx = 0 then -1 / 3 else 1 / 3) else (if cIdx = 0 then -1 / 2 else 1 / 2)) *
        (x 0 - ((if cIdx = 0 then 1 else -1 : ℤ) : ℝ) * x 1) := by
  intro x
  fin_cases i <;> fin_cases cIdx <;>
    simp [B5, Q5, bilinForm, quadForm, matOf, A1, A2, cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2,
      dotProduct, mulVec, Fin.sum_univ_two] <;> ring

private lemma perp_form (i : Fin 2) (cIdx : Fin 2) :
    ∀ x : Fin 2 → ℝ, B5 i (cVec i cIdx) x = 0 ↔
      x 0 = ((if cIdx = 0 then 1 else -1 : ℤ) : ℝ) * x 1 := by
  intro x
  fin_cases i <;> fin_cases cIdx <;>
    simp [B5, bilinForm, matOf, A1, A2, cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2,
      dotProduct, mulVec, Fin.sum_univ_two] <;> constructor <;> intro h <;> linarith

/-- The statement of Lemma 6.6.8 for one triple `(i, j, cIdx)` (used to split the proof). -/
private def KappaClaim (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) : Prop :=
    let c : Fin 2 → ℝ := cVec i cIdx
    let a : Fin 2 → ℝ := dataA i j
    let b : Fin 2 → ℝ := dataB i j
    let g : Fin 2 → ℝ := perpGen cIdx
    2 * Q5 i c = -30 ∧
    -B5 i c b = secondIdx i j cIdx ∧
    ∃ P₀ : Finset (Fin 2 → ℝ),
      (∀ μ₀ ∈ P₀,
        (∃ n : Fin 2 → ℤ, μ₀ = a + fun k ↦ (n k : ℝ)) ∧
        0 ≤ B5 i c μ₀ / (2 * Q5 i c) ∧ B5 i c μ₀ / (2 * Q5 i c) < 1) ∧
      (∀ n : Fin 2 → ℤ,
        let μ : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ)
        0 ≤ B5 i c μ / (2 * Q5 i c) → B5 i c μ / (2 * Q5 i c) < 1 →
        ∃! p : {μ₀ // μ₀ ∈ P₀} × {ξ : Fin 2 → ℤ // B5 i c (fun k ↦ (ξ k : ℝ)) = 0},
          μ = p.1.1 + fun k ↦ (p.2.1 k : ℝ)) ∧
      P₀.card = (kappaList i j cIdx).length ∧
      (∀ entry ∈ kappaList i j cIdx,
        ∃ μ₀ ∈ P₀,
          B5 i c μ₀ / (2 * Q5 i c) = entry.1 ∧
          ∃ k : ℤ, μ₀ - entry.1 • c = (entry.2 + (k : ℝ)) • g)

private lemma kappa_case_0_0_0 : KappaClaim 0 0 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0)) =
        (-1 / 3 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0))) (B5 0 (cVec 0 0)) (dataA 0 0)
      (-1 / 3 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-3 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec1, c1_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec1, c1_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 0 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 0 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -4, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 0 + ![((-3 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-3, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num

private lemma kappa_case_0_0_1 : KappaClaim 0 0 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1)) =
        (1 / 3 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1))) (B5 0 (cVec 0 1)) (dataA 0 0)
      (1 / 3 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (2 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec2, c1_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec2, c1_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 0 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 0 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 1, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 0 + ![((2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num

private lemma kappa_case_0_1_0 : KappaClaim 0 1 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0)) =
        (-1 / 3 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0))) (B5 0 (cVec 0 0)) (dataA 0 1)
      (-1 / 3 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-3 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec1, c1_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec1, c1_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 1 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 1 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 1 + ![((-3 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-3, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num

private lemma kappa_case_0_1_1 : KappaClaim 0 1 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1)) =
        (1 / 3 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1))) (B5 0 (cVec 0 1)) (dataA 0 1)
      (1 / 3 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (2 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec2, c1_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec2, c1_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 1 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 1 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 1 + ![((2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num

private lemma kappa_case_0_2_0 : KappaClaim 0 2 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0)) =
        (-1 / 3 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0))) (B5 0 (cVec 0 0)) (dataA 0 2)
      (-1 / 3 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-2 : ℤ) (0 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec1, c1_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec1, c1_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 2 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 2 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 2 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -4, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num

private lemma kappa_case_0_2_1 : KappaClaim 0 2 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1)) =
        (1 / 3 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1))) (B5 0 (cVec 0 1)) (dataA 0 2)
      (1 / 3 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (2 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec2, c1_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec2, c1_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 2 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 2 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 2 + ![((2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num

private lemma kappa_case_0_3_0 : KappaClaim 0 3 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0)) =
        (-1 / 3 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0))) (B5 0 (cVec 0 0)) (dataA 0 3)
      (-1 / 3 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-3 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec1, c1_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec1, c1_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 3 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 3 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 3 + ![((-3 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-3, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num

private lemma kappa_case_0_3_1 : KappaClaim 0 3 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1)) =
        (1 / 3 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1))) (B5 0 (cVec 0 1)) (dataA 0 3)
      (1 / 3 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (2 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec2, c1_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec2, c1_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 3 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 3 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 3 + ![((2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 4, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num

private lemma kappa_case_0_4_0 : KappaClaim 0 4 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0)) =
        (-1 / 3 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0))) (B5 0 (cVec 0 0)) (dataA 0 4)
      (-1 / 3 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-2 : ℤ) (0 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec1, c1_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec1, c1_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 4 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 4 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 4 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -4, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num

private lemma kappa_case_0_4_1 : KappaClaim 0 4 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1)) =
        (1 / 3 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1))) (B5 0 (cVec 0 1)) (dataA 0 4)
      (1 / 3 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (2 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec2, c1_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec2, c1_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 4 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 4 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 4 + ![((2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num

private lemma kappa_case_0_5_0 : KappaClaim 0 5 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0)) =
        (-1 / 3 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 0) x / (2 * Q5 0 (cVec 0 0))) (B5 0 (cVec 0 0)) (dataA 0 5)
      (-1 / 3 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-3 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec1, c1_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec1, c1_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 5 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 5 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num
    · refine ⟨dataA 0 5 + ![((-3 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-3, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c1_1, perpGen] <;> norm_num

private lemma kappa_case_0_5_1 : KappaClaim 0 5 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1)) =
        (1 / 3 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 0 (cVec 0 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 0 (cVec 0 1) x / (2 * Q5 0 (cVec 0 1))) (B5 0 (cVec 0 1)) (dataA 0 5)
      (1 / 3 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (2 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A1, cVec, cVec2, c1_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A1, cVec, cVec2, c1_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl | rfl
    · refine ⟨dataA 0 5 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 5 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num
    · refine ⟨dataA 0 5 + ![((2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 4, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c1_2, perpGen] <;> norm_num

private lemma kappa_case_1_0_0 : KappaClaim 1 0 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0)) =
        (-1 / 2 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0))) (B5 1 (cVec 1 0)) (dataA 1 0)
      (-1 / 2 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-1 : ℤ) (0 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec1, c2_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec1, c2_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 0 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num
    · refine ⟨dataA 1 0 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num

private lemma kappa_case_1_0_1 : KappaClaim 1 0 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1)) =
        (1 / 2 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1))) (B5 1 (cVec 1 1)) (dataA 1 0)
      (1 / 2 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec2, c2_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec2, c2_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 0 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num
    · refine ⟨dataA 1 0 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num

private lemma kappa_case_1_1_0 : KappaClaim 1 1 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0)) =
        (-1 / 2 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0))) (B5 1 (cVec 1 0)) (dataA 1 1)
      (-1 / 2 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-2 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec1, c2_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec1, c2_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 1 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num
    · refine ⟨dataA 1 1 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num

private lemma kappa_case_1_1_1 : KappaClaim 1 1 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1)) =
        (1 / 2 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1))) (B5 1 (cVec 1 1)) (dataA 1 1)
      (1 / 2 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec2, c2_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec2, c2_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 1 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 1, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num
    · refine ⟨dataA 1 1 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num

private lemma kappa_case_1_2_0 : KappaClaim 1 2 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0)) =
        (-1 / 2 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0))) (B5 1 (cVec 1 0)) (dataA 1 2)
      (-1 / 2 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-2 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec1, c2_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec1, c2_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 2 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num
    · refine ⟨dataA 1 2 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num

private lemma kappa_case_1_2_1 : KappaClaim 1 2 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1)) =
        (1 / 2 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1))) (B5 1 (cVec 1 1)) (dataA 1 2)
      (1 / 2 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec2, c2_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec2, c2_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 2 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num
    · refine ⟨dataA 1 2 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num

private lemma kappa_case_1_3_0 : KappaClaim 1 3 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0)) =
        (-1 / 2 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0))) (B5 1 (cVec 1 0)) (dataA 1 3)
      (-1 / 2 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-2 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec1, c2_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec1, c2_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 3 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num
    · refine ⟨dataA 1 3 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num

private lemma kappa_case_1_3_1 : KappaClaim 1 3 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1)) =
        (1 / 2 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1))) (B5 1 (cVec 1 1)) (dataA 1 3)
      (1 / 2 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec2, c2_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec2, c2_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 3 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 1, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num
    · refine ⟨dataA 1 3 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num

private lemma kappa_case_1_4_0 : KappaClaim 1 4 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0)) =
        (-1 / 2 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0))) (B5 1 (cVec 1 0)) (dataA 1 4)
      (-1 / 2 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-2 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec1, c2_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec1, c2_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 4 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num
    · refine ⟨dataA 1 4 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num

private lemma kappa_case_1_4_1 : KappaClaim 1 4 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1)) =
        (1 / 2 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1))) (B5 1 (cVec 1 1)) (dataA 1 4)
      (1 / 2 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec2, c2_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec2, c2_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 4 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 0, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num
    · refine ⟨dataA 1 4 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num

private lemma kappa_case_1_5_0 : KappaClaim 1 5 0 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0)) =
        (-1 / 2 : ℝ) * (x 0 - ((1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 0) x = 0 ↔ x 0 = ((1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 0) x / (2 * Q5 1 (cVec 1 0))) (B5 1 (cVec 1 0)) (dataA 1 5)
      (-1 / 2 : ℝ) (1 : ℤ) hk hp (Finset.Icc (-2 : ℤ) (-1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec1, c2_1, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec1, c2_1, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 5 + ![((-1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -2, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num
    · refine ⟨dataA 1 5 + ![((-2 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨-2, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, -5, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec1, c2_1, perpGen] <;> norm_num

private lemma kappa_case_1_5_1 : KappaClaim 1 5 1 := by
    dsimp only [KappaClaim]
    have hk : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1)) =
        (1 / 2 : ℝ) * (x 0 - ((-1 : ℤ) : ℝ) * x 1) := by
      intro x; rw [kappa_form]; norm_num
    have hp : ∀ x : Fin 2 → ℝ, B5 1 (cVec 1 1) x = 0 ↔ x 0 = ((-1 : ℤ) : ℝ) * x 1 := by
      intro x; rw [perp_form]; norm_num
    obtain ⟨h1, h2, h3⟩ := strip_rep (fun x ↦ B5 1 (cVec 1 1) x / (2 * Q5 1 (cVec 1 1))) (B5 1 (cVec 1 1)) (dataA 1 5)
      (1 / 2 : ℝ) (-1 : ℤ) hk hp (Finset.Icc (0 : ℤ) (1 : ℤ))
      (by
        intro d
        rw [Finset.mem_Icc, hk]
        simp only [dataA, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        constructor
        · rintro ⟨c1, c2⟩
          have e1 := (Int.cast_le (R := ℝ)).2 c1
          have e2 := (Int.cast_le (R := ℝ)).2 c2
          push_cast at e1 e2
          constructor <;> linarith
        · rintro ⟨c1, c2⟩
          constructor
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.le_sub_one_of_lt hc)
            push_cast at e
            linarith
          · by_contra hc
            push_neg at hc
            have e := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt hc)
            push_cast at e
            linarith)
    refine ⟨by simp [Q5, quadForm, matOf, A2, cVec, cVec2, c2_2, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      by simp [B5, bilinForm, matOf, A2, cVec, cVec2, c2_2, dataB, secondIdx, dotProduct, mulVec,
        Fin.sum_univ_two]; norm_num,
      _, h1, h2, by rw [h3]; rfl, ?_⟩
    intro entry hentry
    simp only [kappaList, List.mem_cons, List.mem_nil_iff, or_false] at hentry
    rcases hentry with rfl | rfl
    · refine ⟨dataA 1 5 + ![((0 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 1, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num
    · refine ⟨dataA 1 5 + ![((1 : ℤ) : ℝ), 0],
        Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩, rfl⟩, ?_, 3, ?_⟩
      · rw [hk]; simp [dataA]; norm_num
      · funext r; fin_cases r <;> simp [dataA, cVec, cVec2, c2_2, perpGen] <;> norm_num

end KappaProof

/-- **Lemma 6.6.8** (`p5:lem:kappa-table`). For all `i : Fin 2`, `j : Fin 6`, `cIdx : Fin 2`:
`2 Q_i(c) = -30`, `-B_i(c, b_j) = secondIdx i j cIdx`, and there is a finite representative set
`P₀` for the strip `0 ≤ B_i(c, μ) / (2 Q_i(c)) < 1` in `a_j + ℤ²` modulo `⟨c⟩^⊥_ℤ` (as needed
by `MockTheta.SeventhOrder.betaSum_reduce`) whose `(κ, λ mod 1)` data match `kappaList i j cIdx`
(with `μ₀ - κ c = λ g`, `g = perpGen cIdx`). -/
theorem kappa_table (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) :
    let c : Fin 2 → ℝ := cVec i cIdx
    let a : Fin 2 → ℝ := dataA i j
    let b : Fin 2 → ℝ := dataB i j
    let g : Fin 2 → ℝ := perpGen cIdx
    2 * Q5 i c = -30 ∧
    -B5 i c b = secondIdx i j cIdx ∧
    ∃ P₀ : Finset (Fin 2 → ℝ),
      (∀ μ₀ ∈ P₀,
        (∃ n : Fin 2 → ℤ, μ₀ = a + fun k ↦ (n k : ℝ)) ∧
        0 ≤ B5 i c μ₀ / (2 * Q5 i c) ∧ B5 i c μ₀ / (2 * Q5 i c) < 1) ∧
      (∀ n : Fin 2 → ℤ,
        let μ : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ)
        0 ≤ B5 i c μ / (2 * Q5 i c) → B5 i c μ / (2 * Q5 i c) < 1 →
        ∃! p : {μ₀ // μ₀ ∈ P₀} × {ξ : Fin 2 → ℤ // B5 i c (fun k ↦ (ξ k : ℝ)) = 0},
          μ = p.1.1 + fun k ↦ (p.2.1 k : ℝ)) ∧
      P₀.card = (kappaList i j cIdx).length ∧
      (∀ entry ∈ kappaList i j cIdx,
        ∃ μ₀ ∈ P₀,
          B5 i c μ₀ / (2 * Q5 i c) = entry.1 ∧
          ∃ k : ℤ, μ₀ - entry.1 • c = (entry.2 + (k : ℝ)) • g) := by
  match i, j, cIdx with
  | 0, 0, 0 => exact kappa_case_0_0_0
  | 0, 0, 1 => exact kappa_case_0_0_1
  | 0, 1, 0 => exact kappa_case_0_1_0
  | 0, 1, 1 => exact kappa_case_0_1_1
  | 0, 2, 0 => exact kappa_case_0_2_0
  | 0, 2, 1 => exact kappa_case_0_2_1
  | 0, 3, 0 => exact kappa_case_0_3_0
  | 0, 3, 1 => exact kappa_case_0_3_1
  | 0, 4, 0 => exact kappa_case_0_4_0
  | 0, 4, 1 => exact kappa_case_0_4_1
  | 0, 5, 0 => exact kappa_case_0_5_0
  | 0, 5, 1 => exact kappa_case_0_5_1
  | 1, 0, 0 => exact kappa_case_1_0_0
  | 1, 0, 1 => exact kappa_case_1_0_1
  | 1, 1, 0 => exact kappa_case_1_1_0
  | 1, 1, 1 => exact kappa_case_1_1_1
  | 1, 2, 0 => exact kappa_case_1_2_0
  | 1, 2, 1 => exact kappa_case_1_2_1
  | 1, 3, 0 => exact kappa_case_1_3_0
  | 1, 3, 1 => exact kappa_case_1_3_1
  | 1, 4, 0 => exact kappa_case_1_4_0
  | 1, 4, 1 => exact kappa_case_1_4_1
  | 1, 5, 0 => exact kappa_case_1_5_0
  | 1, 5, 1 => exact kappa_case_1_5_1

private lemma B5_xy (i : Fin 2) (x y : Fin 2 → ℝ) :
    B5 i x y = 5 * x 0 * y 0 - (if i = 0 then 2 else 3) * x 1 * y 1 := by
  fin_cases i <;>
    simp [B5, MockTheta.IndefiniteTheta.bilinForm, matOf, A1, A2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

private lemma Q5_x (i : Fin 2) (x : Fin 2 → ℝ) :
    Q5 i x = (5 * x 0 ^ 2 - (if i = 0 then 2 else 3) * x 1 ^ 2) / 2 := by
  fin_cases i <;>
    simp [Q5, MockTheta.IndefiniteTheta.quadForm, matOf, A1, A2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- Integer generator of `⟨c⟩^⊥_ℤ`. -/
private def perpGenZ (cIdx : Fin 2) : Fin 2 → ℤ := ![1, if cIdx = 0 then 1 else -1]

private lemma perpGenZ_cast (cIdx : Fin 2) (t : ℤ) :
    (fun k ↦ ((t * perpGenZ cIdx k : ℤ) : ℝ)) = (t : ℝ) • perpGen cIdx := by
  funext k; fin_cases cIdx <;> fin_cases k <;> simp [perpGenZ, perpGen]

private lemma inner_theta_a (i cIdx : Fin 2) (ξ : Fin 2 → ℤ) :
    B5 i (cVec i cIdx) (fun k ↦ (ξ k : ℝ)) = 0 ↔
      ∃ t : ℤ, (fun k ↦ (ξ k : ℝ)) = (t : ℝ) • perpGen cIdx := by
  constructor
  · intro h
    refine ⟨ξ 0, ?_⟩
    funext k
    fin_cases i <;> fin_cases cIdx <;> fin_cases k <;>
      simp [B5_xy, cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2, perpGen] at h ⊢ <;>
      first | linarith | (apply Int.cast_injective (α := ℝ); linarith)
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    fin_cases i <;> fin_cases cIdx <;>
      simp [B5_xy, cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2, perpGen] at h0 h1 ⊢ <;>
      rw [h0, h1] <;> ring

private lemma inner_theta_b (i cIdx : Fin 2) (t : ℝ) :
    Q5 i (t • perpGen cIdx) = (if i = 0 then 3 / 2 else 1) * t ^ 2 := by
  fin_cases i <;> fin_cases cIdx <;> simp [Q5_x, perpGen] <;> ring

/-- Twice the phase `θ`, tabulated. -/
private def twoTheta : Fin 2 → Fin 6 → Fin 2 → ℤ
  | 0, 2, 0 => 1
  | 0, 2, 1 => 9
  | 0, 3, 0 => -3
  | 0, 3, 1 => 13
  | 0, _, 0 => -1
  | 0, _, 1 => 1
  | 1, 2, 0 => 0
  | 1, 2, 1 => 2
  | 1, 3, 0 => 0
  | 1, 3, 1 => 2
  | 1, _, 0 => -1
  | 1, _, 1 => 1

private lemma theta_val (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) (κ : ℝ) :
    B5 i (perpGen cIdx) (dataB i j - κ • cVec i cIdx) = (twoTheta i j cIdx : ℝ) / 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases cIdx <;>
    simp [B5_xy, cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2, perpGen, dataB, twoTheta] <;>
    norm_num <;> ring


private lemma B5_smul_left (i : Fin 2) (r : ℝ) (x y : Fin 2 → ℝ) :
    B5 i (r • x) y = r * B5 i x y := by
  simp only [B5_xy, Pi.smul_apply, smul_eq_mul]; ring

/-- The inner sum as a sum over `t ∈ ℤ`. -/
private lemma innerXi_eq_sum (i cIdx : Fin 2) (j : Fin 6) (μ₀ : Fin 2 → ℝ) (lam : ℝ) (τ : ℂ)
    (hμ : μ₀ - (B5 i (cVec i cIdx) μ₀ / (2 * Q5 i (cVec i cIdx))) • cVec i cIdx =
      lam • perpGen cIdx) :
    innerXi i (cVec i cIdx) μ₀ (dataB i j) τ =
      ∑' t : ℤ,
        cexp (2 * π * I * (((if i = 0 then 3 / 2 else 1) * ((t : ℝ) + lam) ^ 2 : ℝ) : ℂ) * τ +
        2 * π * I * ((((t : ℝ) + lam) * ((twoTheta i j cIdx : ℝ) / 2) : ℝ) : ℂ)) := by
  set c := cVec i cIdx
  set g := perpGen cIdx
  have hmem : ∀ t : ℤ, B5 i c (fun k ↦ ((t * perpGenZ cIdx k : ℤ) : ℝ)) = 0 := fun t =>
    (inner_theta_a i cIdx _).2 ⟨t, perpGenZ_cast cIdx t⟩
  let e : ℤ ≃ {ξ : Fin 2 → ℤ // B5 i c (fun k ↦ (ξ k : ℝ)) = 0} :=
    { toFun := fun t => ⟨fun k => t * perpGenZ cIdx k, hmem t⟩
      invFun := fun ξ => ξ.1 0
      left_inv := fun t => by simp [perpGenZ]
      right_inv := fun ξ => by
        obtain ⟨t, ht⟩ := (inner_theta_a i cIdx ξ.1).1 ξ.2
        apply Subtype.ext
        funext k
        have h0 := congrFun ht 0
        have hk := congrFun ht k
        have : ξ.1 0 = t := by
          fin_cases cIdx <;> simp [perpGen] at h0 <;> exact_mod_cast h0
        show ξ.1 0 * perpGenZ cIdx k = ξ.1 k
        rw [this]
        apply Int.cast_injective (α := ℝ)
        rw [hk]
        fin_cases cIdx <;> fin_cases k <;> simp [perpGen, perpGenZ] }
  unfold innerXi
  simp only []
  rw [hμ, ← e.tsum_eq]
  refine tsum_congr fun t => ?_
  have hα : lam • g + (fun k ↦ (((e t).1 k : ℤ) : ℝ)) = ((t : ℝ) + lam) • g := by
    show lam • g + (fun k ↦ ((t * perpGenZ cIdx k : ℤ) : ℝ)) = _
    rw [perpGenZ_cast, ← add_smul, add_comm]
  rw [hα, inner_theta_b]
  rw [B5_smul_left, theta_val]


private lemma half_int_iff (m : ℤ) : (∃ n : ℤ, (m : ℝ) / 2 = n) ↔ m % 2 = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have : m = 2 * n := by
      have h : (m : ℝ) = 2 * n := by linarith
      exact_mod_cast h
    omega
  · intro h
    refine ⟨m / 2, ?_⟩
    have : m = 2 * (m / 2) := by omega
    rw [div_eq_iff (two_ne_zero), mul_comm]
    exact_mod_cast this

private lemma half_odd_iff (m : ℤ) : (∃ n : ℤ, (m : ℝ) / 2 = n + 1 / 2) ↔ m % 2 = 1 := by
  constructor
  · rintro ⟨n, hn⟩
    have : m = 2 * n + 1 := by
      have h : (m : ℝ) = 2 * n + 1 := by linarith
      exact_mod_cast h
    omega
  · intro h
    refine ⟨m / 2, ?_⟩
    have : m = 2 * (m / 2) + 1 := by omega
    have h' : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast this
    rw [h']; ring

private lemma term_half (qc K θ' lam : ℝ) (t n : ℤ) (τ : ℂ) (hK : K = 2 * qc)
    (hθ : θ' = n + 1 / 2) :
    cexp (2 * π * I * ((qc * ((t : ℝ) + lam) ^ 2 : ℝ) : ℂ) * τ +
        2 * π * I * ((((t : ℝ) + lam) * θ' : ℝ) : ℂ)) =
      cexp (2 * π * I * ((lam * θ' : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ t * cexp (K * π * I * (((t : ℝ) + lam : ℝ) : ℂ) ^ 2 * τ)) := by
  have hm1 : (-1 : ℂ) ^ t = cexp (t * (π * I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hm1, ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨t * n, ?_⟩
  subst hK hθ
  push_cast
  ring

private lemma term_int (qc K θ' lam : ℝ) (t n : ℤ) (τ : ℂ) (hK : K = 2 * qc)
    (hθ : θ' = n) :
    cexp (2 * π * I * ((qc * ((t : ℝ) + lam) ^ 2 : ℝ) : ℂ) * τ +
        2 * π * I * ((((t : ℝ) + lam) * θ' : ℝ) : ℂ)) =
      cexp (2 * π * I * ((lam * θ' : ℝ) : ℂ)) *
        cexp (K * π * I * (((t : ℝ) + lam : ℝ) : ℂ) ^ 2 * τ) := by
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨t * n, ?_⟩
  subst hK hθ
  push_cast
  ring

/-! ### Row 6.6.4: The inner sum `Ξ_{μ₀}` is a unary theta (`p5:lem:inner-is-Psi`) -/

/-- **Lemma 6.6.4** (`p5:lem:inner-is-Psi`). Let `i : Fin 2` (`0 ↦ A₁`, `1 ↦ A₂`), let
`c = cVec i cIdx` be `c^{(i)}_1` (`cIdx = 0`) or `c^{(i)}_2` (`cIdx = 1`), and let
`g = perpGen cIdx` (`(1, 1)` for `c₁`, `(1, -1)` for `c₂`). Then
(a) `⟨c⟩^⊥_ℤ = ℤ g`;
(b) `Q_1(t g) = (3/2) t²` and `Q_2(t g) = t²`;
(c) for each of the twelve characteristics `b = dataB i j`, `θ := B_i(g, b^⊥)` with
`b^⊥ = b - (B_i(c, b) / 2Q_i(c)) c` satisfies `2θ ∈ ℤ`; for `i = 0` always `θ ≡ 1/2 (mod 1)`;
for `i = 1`, `θ ∈ ℤ` exactly for `j ∈ {2, 3}` (`b = (1/10, 1/6)`, the components
`φ₀(-q^{1/2})`, `φ₁(-q^{1/2})`);
(d) for every `μ₀` with `μ₀^⊥ = μ₀ - (B_i(c, μ₀) / 2Q_i(c)) c = λ g` and `τ ∈ ℍ`, the inner sum
`Ξ_{μ₀}` of Proposition 6.5.1 (`innerXi`) is `e^{2πiλθ} Ψ₃(λ; τ)` if `i = 0`, `θ ≡ 1/2`;
`e^{2πiλθ} Ψ₂(λ; τ)` if `i = 1`, `θ ≡ 1/2`; and `e^{2πiλθ} Φ₂(λ; τ)` if `i = 1`, `θ ≡ 0`
(`Ψ₃ = Psi`). -/
theorem inner_theta (i cIdx : Fin 2) :
    let c : Fin 2 → ℝ := cVec i cIdx
    let g : Fin 2 → ℝ := perpGen cIdx
    (∀ ξ : Fin 2 → ℤ,
      B5 i c (fun k ↦ (ξ k : ℝ)) = 0 ↔ ∃ t : ℤ, (fun k ↦ (ξ k : ℝ)) = (t : ℝ) • g) ∧
    (∀ t : ℝ, Q5 i (t • g) = (if i = 0 then 3 / 2 else 1) * t ^ 2) ∧
    ∀ j : Fin 6,
      let b : Fin 2 → ℝ := dataB i j
      let θ : ℝ := B5 i g (b - (B5 i c b / (2 * Q5 i c)) • c)
      (∃ n : ℤ, 2 * θ = n) ∧
      (i = 0 → ∃ n : ℤ, θ = n + 1 / 2) ∧
      (i = 1 → ((∃ n : ℤ, θ = n) ↔ (j = 2 ∨ j = 3))) ∧
      ∀ (μ₀ : Fin 2 → ℝ) (lam : ℝ) {τ : ℂ}, 0 < τ.im →
        μ₀ - (B5 i c μ₀ / (2 * Q5 i c)) • c = lam • g →
        ((∃ n : ℤ, θ = n + 1 / 2) →
          innerXi i c μ₀ b τ =
            cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) *
              (if i = 0 then Psi lam τ else Psi2 lam τ)) ∧
        (i = 1 → (∃ n : ℤ, θ = n) →
          innerXi i c μ₀ b τ = cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * Phi2 lam τ) := by
  dsimp only
  refine ⟨inner_theta_a i cIdx, inner_theta_b i cIdx, fun j => ?_⟩
  simp only [theta_val]
  refine ⟨⟨twoTheta i j cIdx, by ring⟩, ?_, ?_, ?_⟩
  · rintro rfl
    rw [half_odd_iff]
    revert j cIdx; decide
  · rintro rfl
    rw [half_int_iff]
    revert j cIdx; decide
  · intro μ₀ lam τ _ hμ
    rw [innerXi_eq_sum i cIdx j μ₀ lam τ hμ]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun hi ⟨n, hn⟩ => ?_⟩
    · split_ifs with hi
      · subst hi
        show _ = _ * MockTheta.SeventhOrder.innerPsi lam τ
        unfold MockTheta.SeventhOrder.innerPsi
        rw [← tsum_mul_left]
        refine tsum_congr fun t => ?_
        exact term_half (3 / 2) 3 _ lam t n τ (by norm_num) hn
      · unfold Psi2
        rw [← tsum_mul_left]
        refine tsum_congr fun t => ?_
        have := term_half 1 2 _ lam t n τ (by norm_num) hn
        push_cast at this ⊢
        exact this
    · subst hi
      unfold Phi2
      rw [← tsum_mul_left]
      refine tsum_congr fun t => ?_
      have := term_int 1 2 _ lam t n τ (by norm_num) hn
      push_cast at this ⊢
      exact this


private lemma R_direct {τ : ℂ} (hτ : 0 < τ.im) (κ s t : ℝ) (m : ℤ) (h : s - t = m) :
    Rab κ s (30 * τ) = cexp (-2 * π * I * (κ * (s - t) : ℂ)) * Rab κ t (30 * τ) := by
  have h30 : 0 < (30 * τ).im := by simp; linarith
  have hs : s = t + m := by linarith
  have := (R_periodic κ t m h30).2.1
  rw [← hs] at this
  have hc : ((s : ℂ) - t) = (m : ℂ) := by exact_mod_cast h
  rw [this, hc]; ring_nf

private lemma R_reflect {τ : ℂ} (hτ : 0 < τ.im) (κ s t : ℝ) (m : ℤ) (h : s + t = m) :
    Rab κ s (30 * τ) = -cexp (-2 * π * I * (κ * (s + t) : ℂ)) * Rab (1 - κ) t (30 * τ) := by
  have h30 : 0 < (30 * τ).im := by simp; linarith
  have hs : s = -t + m := by linarith
  have h1 := (R_periodic κ (-t) m h30).2.1
  rw [← hs] at h1
  have h2 := (R_periodic (-κ) (-t) 0 h30).2.2.2
  simp only [neg_neg] at h2
  have h3 := (R_periodic (-κ) t 0 h30).1
  rw [h1, h2, ← h3, show -κ + 1 = 1 - κ by ring,
    show ((s : ℂ) + t) = (m : ℂ) by exact_mod_cast h]
  ring_nf


/-- Strip representatives modulo an additive set `O` of integer vectors. -/
private def IsStripReps (κ : (Fin 2 → ℝ) → ℝ) (O : (Fin 2 → ℤ) → Prop) (a : Fin 2 → ℝ)
    (P : Finset (Fin 2 → ℝ)) : Prop :=
  (∀ μ₀ ∈ P, (∃ n : Fin 2 → ℤ, μ₀ = a + fun k ↦ (n k : ℝ)) ∧ 0 ≤ κ μ₀ ∧ κ μ₀ < 1) ∧
  (∀ n : Fin 2 → ℤ,
    let μ : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ)
    0 ≤ κ μ → κ μ < 1 →
    ∃! p : {μ₀ // μ₀ ∈ P} × {ξ : Fin 2 → ℤ // O ξ}, μ = p.1.1 + fun k ↦ (p.2.1 k : ℝ))

private lemma stripReps_decomp {κ : (Fin 2 → ℝ) → ℝ} {O : (Fin 2 → ℤ) → Prop} {a : Fin 2 → ℝ}
    {P Q : Finset (Fin 2 → ℝ)} (hP : IsStripReps κ O a P) (hQ : IsStripReps κ O a Q)
    {μ₀ : Fin 2 → ℝ} (h : μ₀ ∈ P) :
    ∃ p ∈ Q, ∃ ξ : Fin 2 → ℤ, O ξ ∧ μ₀ = p + fun k ↦ (ξ k : ℝ) := by
  obtain ⟨⟨n, rfl⟩, h0, h1⟩ := hP.1 μ₀ h
  obtain ⟨⟨⟨p, hp⟩, ⟨ξ, hξ⟩⟩, he, -⟩ := hQ.2 n h0 h1
  exact ⟨p, hp, ξ, hξ, he⟩

private lemma stripReps_unique {κ : (Fin 2 → ℝ) → ℝ} {O : (Fin 2 → ℤ) → Prop} {a : Fin 2 → ℝ}
    (hκ : ∀ μ ξ, O ξ → κ (μ + fun k ↦ (ξ k : ℝ)) = κ μ)
    {P : Finset (Fin 2 → ℝ)} (hP : IsStripReps κ O a P) {p₁ p₂ : Fin 2 → ℝ} (h₁ : p₁ ∈ P)
    (h₂ : p₂ ∈ P) {ξ₁ ξ₂ : Fin 2 → ℤ} (hξ₁ : O ξ₁) (hξ₂ : O ξ₂)
    (he : p₁ + (fun k ↦ (ξ₁ k : ℝ)) = p₂ + fun k ↦ (ξ₂ k : ℝ)) : p₁ = p₂ := by
  obtain ⟨⟨n, hn⟩, h0, h1⟩ := hP.1 p₁ h₁
  subst hn
  have hpt : (a + fun k ↦ (((n + ξ₁) k : ℤ) : ℝ)) =
      (a + fun k ↦ (n k : ℝ)) + fun k ↦ (ξ₁ k : ℝ) := by
    funext k; simp; ring
  have hm := hP.2 (n + ξ₁)
  simp only [] at hm
  rw [hpt, hκ _ _ hξ₁] at hm
  obtain ⟨_, -, huniq⟩ := hm h0 h1
  have e1 := huniq (⟨_, h₁⟩, ⟨ξ₁, hξ₁⟩) rfl
  have e2 := huniq (⟨p₂, h₂⟩, ⟨ξ₂, hξ₂⟩) he
  exact congrArg (fun p => p.1.1) (e1.trans e2.symm)

private lemma sum_stripReps_eq {κ : (Fin 2 → ℝ) → ℝ} {O : (Fin 2 → ℤ) → Prop}
    (hO0 : O 0) (hOadd : ∀ ξ ξ', O ξ → O ξ' → O (ξ + ξ')) {a : Fin 2 → ℝ}
    (hκ : ∀ μ ξ, O ξ → κ (μ + fun k ↦ (ξ k : ℝ)) = κ μ)
    {P Q : Finset (Fin 2 → ℝ)} (hP : IsStripReps κ O a P) (hQ : IsStripReps κ O a Q)
    (V : (Fin 2 → ℝ) → ℂ) (hV : ∀ μ ξ, O ξ → V (μ + fun k ↦ (ξ k : ℝ)) = V μ) :
    ∑ μ₀ ∈ P, V μ₀ = ∑ μ₀ ∈ Q, V μ₀ := by
  classical
  refine Finset.sum_bij' (fun μ₀ h => (stripReps_decomp hP hQ h).choose)
    (fun μ₀ h => (stripReps_decomp hQ hP h).choose)
    (fun μ₀ h => (stripReps_decomp hP hQ h).choose_spec.1)
    (fun μ₀ h => (stripReps_decomp hQ hP h).choose_spec.1) ?_ ?_ ?_
  · intro μ₀ h
    obtain ⟨hq, ξ, hξ, he⟩ := (stripReps_decomp hP hQ h).choose_spec
    set q := (stripReps_decomp hP hQ h).choose
    obtain ⟨hp, ξ', hξ', he'⟩ := (stripReps_decomp hQ hP hq).choose_spec
    refine stripReps_unique hκ hP hp h (hOadd _ _ hξ' hξ) hO0 ?_
    funext k
    have h1 := congrFun he k
    have h2 := congrFun he' k
    simp only [Pi.add_apply, Pi.zero_apply, Int.cast_add, Int.cast_zero] at h1 h2 ⊢
    linarith
  · intro μ₀ h
    obtain ⟨hq, ξ, hξ, he⟩ := (stripReps_decomp hQ hP h).choose_spec
    set q := (stripReps_decomp hQ hP h).choose
    obtain ⟨hp, ξ', hξ', he'⟩ := (stripReps_decomp hP hQ hq).choose_spec
    refine stripReps_unique hκ hQ hp h (hOadd _ _ hξ' hξ) hO0 ?_
    funext k
    have h1 := congrFun he k
    have h2 := congrFun he' k
    simp only [Pi.add_apply, Pi.zero_apply, Int.cast_add, Int.cast_zero] at h1 h2 ⊢
    linarith
  · intro μ₀ h
    obtain ⟨-, ξ, hξ, he⟩ := (stripReps_decomp hP hQ h).choose_spec
    conv_lhs => rw [he]
    exact hV _ _ hξ


private lemma sum_eq_list_sum {P₀ : Finset (Fin 2 → ℝ)} {L : List (ℝ × ℝ)}
    (κ : (Fin 2 → ℝ) → ℝ) (V : (Fin 2 → ℝ) → ℂ) (W : ℝ × ℝ → ℂ)
    (hcard : P₀.card = L.length) (hnd : (L.map Prod.fst).Nodup)
    (hent : ∀ e ∈ L, ∃ μ₀ ∈ P₀, κ μ₀ = e.1 ∧ V μ₀ = W e) :
    ∑ μ₀ ∈ P₀, V μ₀ = (L.map W).sum := by
  classical
  have hLnd : L.Nodup := List.Nodup.of_map _ hnd
  let f : ℝ × ℝ → Fin 2 → ℝ := fun e => if h : e ∈ L then (hent e h).choose else 0
  have hf : ∀ e ∈ L, f e ∈ P₀ ∧ κ (f e) = e.1 ∧ V (f e) = W e := by
    intro e he
    simp only [f, he, dite_true]
    exact (hent e he).choose_spec
  have hinj : Set.InjOn f L.toFinset := by
    intro e he e' he' hee
    simp only [Finset.mem_coe, List.mem_toFinset] at he he'
    have h1 : e.1 = e'.1 := by rw [← (hf e he).2.1, ← (hf e' he').2.1, hee]
    exact (List.inj_on_of_nodup_map hnd) he he' h1
  have hsub : L.toFinset.image f ⊆ P₀ := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact (hf e (List.mem_toFinset.1 he)).1
  have hcard' : (L.toFinset.image f).card = P₀.card := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hLnd, hcard]
  have heq : L.toFinset.image f = P₀ := Finset.eq_of_subset_of_card_le hsub hcard'.ge
  rw [← heq, Finset.sum_image hinj, ← List.sum_toFinset _ hLnd]
  refine Finset.sum_congr rfl fun e he => (hf e (List.mem_toFinset.1 he)).2.2


/-- The inner theta `Ψ_*` attached to component `(i, j)` (`p5:lem:inner-is-Psi`). -/
private noncomputable def PsiStar (i : Fin 2) (j : Fin 6) (lam : ℝ) (τ : ℂ) : ℂ :=
  if i = 0 then Psi lam τ else if j = 2 ∨ j = 3 then Phi2 lam τ else Psi2 lam τ

private lemma cexp_half_odd (m : ℤ) (hm : m % 2 = 1) :
    cexp (2 * π * I * (((m : ℝ) / 2 : ℝ) : ℂ)) = -1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
  have : 2 * π * I * ((((2 * n + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) = n * (2 * π * I) + π * I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

private lemma cexp_half_even (m : ℤ) (hm : m % 2 = 0) :
    cexp (2 * π * I * (((m : ℝ) / 2 : ℝ) : ℂ)) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
  have : 2 * π * I * ((((2 * n : ℤ) : ℝ) / 2 : ℝ) : ℂ) = n * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma PsiStar_shift (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) {τ : ℂ} (hτ : 0 < τ.im)
    (lam : ℝ) (k : ℤ) :
    cexp (2 * π * I * (((lam + k) * ((twoTheta i j cIdx : ℝ) / 2) : ℝ) : ℂ)) *
        PsiStar i j (lam + k) τ =
      cexp (2 * π * I * ((lam * ((twoTheta i j cIdx : ℝ) / 2) : ℝ) : ℂ)) * PsiStar i j lam τ := by
  set θ : ℝ := (twoTheta i j cIdx : ℝ) / 2
  let G : ℝ → ℂ := fun l => cexp (2 * π * I * ((l * θ : ℝ) : ℂ)) * PsiStar i j l τ
  have hstep : ∀ l, PsiStar i j (l + 1) τ * cexp (2 * π * I * ((θ : ℝ) : ℂ)) = PsiStar i j l τ := by
    intro l
    unfold PsiStar
    by_cases hi : i = 0
    · subst hi
      have hp : cexp (2 * π * I * ((θ : ℝ) : ℂ)) = -1 :=
        cexp_half_odd (twoTheta 0 j cIdx) (by revert j cIdx; decide)
      simp only [ite_true]
      show MockTheta.SeventhOrder.innerPsi (l + 1) τ * _ = MockTheta.SeventhOrder.innerPsi l τ
      rw [(MockTheta.SeventhOrder.innerTheta_props hτ).2.1 l, hp]; ring
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
      by_cases hj : j = 2 ∨ j = 3
      · have hp : cexp (2 * π * I * ((θ : ℝ) : ℂ)) = 1 := cexp_half_even (twoTheta 1 j cIdx) (by
          revert hj; revert j cIdx; decide)
        rw [if_pos hj, if_pos hj, (Phi2_eval hτ).2.1 l, hp, mul_one]
      · have hp : cexp (2 * π * I * ((θ : ℝ) : ℂ)) = -1 := cexp_half_odd (twoTheta 1 j cIdx) (by
          revert hj; revert j cIdx; decide)
        rw [if_neg hj, if_neg hj, (Psi2_eval hτ).2.1 l, hp]; ring
  have hper : Function.Periodic G 1 := by
    intro l
    simp only [G]
    rw [← hstep l, show ((l + 1) * θ : ℝ) = l * θ + θ by ring]
    push_cast
    rw [mul_add, Complex.exp_add]; ring
  have := (hper.int_mul k) lam
  simp only [G, mul_one] at this
  exact this


private lemma twoTheta_par0 : ∀ j cIdx, twoTheta 0 j cIdx % 2 = 1 := by decide

private lemma twoTheta_par1 : ∀ j cIdx, (j = 2 ∨ j = 3) → twoTheta 1 j cIdx % 2 = 0 := by decide

private lemma twoTheta_par1' : ∀ j cIdx, ¬(j = 2 ∨ j = 3) → twoTheta 1 j cIdx % 2 = 1 := by
  decide

private lemma innerXi_PsiStar (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) {τ : ℂ} (hτ : 0 < τ.im)
    (μ₀ : Fin 2 → ℝ) (lam : ℝ)
    (hμ : μ₀ - (B5 i (cVec i cIdx) μ₀ / (2 * Q5 i (cVec i cIdx))) • cVec i cIdx =
      lam • perpGen cIdx) :
    innerXi i (cVec i cIdx) μ₀ (dataB i j) τ =
      cexp (2 * π * I * ((lam * ((twoTheta i j cIdx : ℝ) / 2) : ℝ) : ℂ)) * PsiStar i j lam τ := by
  obtain ⟨-, -, hj⟩ := inner_theta i cIdx
  obtain ⟨-, -, -, hd⟩ := hj j
  have hd' := hd μ₀ lam hτ hμ
  simp only [theta_val] at hd'
  unfold PsiStar
  by_cases hi : i = 0
  · subst hi
    rw [hd'.1 ((half_odd_iff _).2 (twoTheta_par0 j cIdx))]
    simp
  · have hi1 : i = 1 := by omega
    subst hi1
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false] at hd' ⊢
    by_cases hjj : j = 2 ∨ j = 3
    · rw [ite_cond_eq_true _ _ (eq_true hjj), hd'.2 trivial ((half_int_iff _).2 (twoTheta_par1 j cIdx hjj))]
    · rw [ite_cond_eq_false _ _ (eq_false hjj), hd'.1 ((half_odd_iff _).2 (twoTheta_par1' j cIdx hjj))]

private lemma B5_add_right'' (i : Fin 2) (x y z : Fin 2 → ℝ) :
    B5 i x (y + z) = B5 i x y + B5 i x z := by
  simp only [B5_xy, Pi.add_apply]; ring

private lemma innerXi_shift (i : Fin 2) (c b μ : Fin 2 → ℝ) (τ : ℂ) (ξ : Fin 2 → ℤ)
    (hξ : B5 i c (fun k ↦ (ξ k : ℝ)) = 0) :
    innerXi i c (μ + fun k ↦ (ξ k : ℝ)) b τ = innerXi i c μ b τ := by
  have hB : B5 i c (μ + fun k ↦ (ξ k : ℝ)) = B5 i c μ := by
    rw [B5_add_right'', hξ, add_zero]
  let e : {x : Fin 2 → ℤ // B5 i c (fun k ↦ (x k : ℝ)) = 0} ≃
      {x : Fin 2 → ℤ // B5 i c (fun k ↦ (x k : ℝ)) = 0} :=
    Equiv.subtypeEquiv (Equiv.addRight ξ) (fun x => by
      simp only [Equiv.coe_addRight]
      have : (fun k ↦ (((x + ξ) k : ℤ) : ℝ)) = (fun k ↦ (x k : ℝ)) + fun k ↦ (ξ k : ℝ) := by
        funext k; simp
      rw [this, B5_add_right'', hξ, add_zero])
  have hα : ∀ x : Fin 2 → ℤ,
      ((μ + fun k ↦ (ξ k : ℝ)) - (B5 i c (μ + fun k ↦ (ξ k : ℝ)) / (2 * Q5 i c)) • c +
        fun k ↦ (x k : ℝ)) =
      (μ - (B5 i c μ / (2 * Q5 i c)) • c + fun k ↦ (((x + ξ) k : ℤ) : ℝ)) := by
    intro x; rw [hB]; funext k; simp; ring
  unfold innerXi
  simp only []
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [e, Equiv.subtypeEquiv_apply, Equiv.coe_addRight, hα]


private lemma kappaList_nodup (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) :
    ((kappaList i j cIdx).map Prod.fst).Nodup := by
  fin_cases i <;> fin_cases j <;> fin_cases cIdx <;> norm_num [kappaList]

private lemma ledger_sum (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) {τ : ℂ} (hτ : 0 < τ.im)
    (P : Finset (Fin 2 → ℝ))
    (hP : IsStripReps (fun μ ↦ B5 i (cVec i cIdx) μ / (2 * Q5 i (cVec i cIdx)))
      (fun ξ ↦ B5 i (cVec i cIdx) (fun k ↦ (ξ k : ℝ)) = 0) (dataA i j) P) :
    ∑ μ₀ ∈ P, Rab (B5 i (cVec i cIdx) μ₀ / (2 * Q5 i (cVec i cIdx)))
        (-B5 i (cVec i cIdx) (dataB i j)) (30 * τ) * innerXi i (cVec i cIdx) μ₀ (dataB i j) τ =
      ((kappaList i j cIdx).map fun e ↦ Rab e.1 (secondIdx i j cIdx) (30 * τ) *
        (cexp (2 * π * I * ((e.2 * ((twoTheta i j cIdx : ℝ) / 2) : ℝ) : ℂ)) *
          PsiStar i j e.2 τ)).sum := by
  set c := cVec i cIdx with hc
  obtain ⟨-, hs, P₀, h1, h2, hcard, hent⟩ := kappa_table i j cIdx
  have hlin : ∀ μ (ξ : Fin 2 → ℤ), B5 i c (fun k ↦ (ξ k : ℝ)) = 0 →
      B5 i c (μ + fun k ↦ (ξ k : ℝ)) = B5 i c μ := fun μ ξ hξ => by
    rw [B5_add_right'', hξ, add_zero]
  have hO0 : B5 i c (fun k ↦ (((0 : Fin 2 → ℤ) k : ℤ) : ℝ)) = 0 := by simp [B5_xy]
  have hOadd : ∀ ξ ξ' : Fin 2 → ℤ, B5 i c (fun k ↦ (ξ k : ℝ)) = 0 →
      B5 i c (fun k ↦ (ξ' k : ℝ)) = 0 → B5 i c (fun k ↦ (((ξ + ξ') k : ℤ) : ℝ)) = 0 := by
    intro ξ ξ' h h'
    have : (fun k ↦ (((ξ + ξ') k : ℤ) : ℝ)) = (fun k ↦ (ξ k : ℝ)) + fun k ↦ (ξ' k : ℝ) := by
      funext k; simp
    rw [this, B5_add_right'', h, h', add_zero]
  have hP₀ : IsStripReps (fun μ ↦ B5 i c μ / (2 * Q5 i c))
      (fun ξ ↦ B5 i c (fun k ↦ (ξ k : ℝ)) = 0) (dataA i j) P₀ := ⟨h1, h2⟩
  rw [sum_stripReps_eq hO0 hOadd (fun μ ξ hξ => by simp only [hlin μ ξ hξ]) hP hP₀ _
    (fun μ ξ hξ => by simp only [hlin μ ξ hξ, innerXi_shift i c _ μ τ ξ hξ])]
  refine sum_eq_list_sum (fun μ ↦ B5 i c μ / (2 * Q5 i c)) _ _ hcard (kappaList_nodup i j cIdx)
    (fun e he => ?_)
  obtain ⟨μ₀, hμ₀, hκe, k, hk⟩ := hent e he
  refine ⟨μ₀, hμ₀, hκe, ?_⟩
  rw [hκe, hs, innerXi_PsiStar i j cIdx hτ μ₀ (e.2 + k) (by rw [hκe]; exact hk),
    PsiStar_shift i j cIdx hτ]


private lemma eta_poch'' (τ : ℂ) :
    LerchSums.eta τ = cexp (2 * π * I * τ / 24) * MockTheta.BaileyChain.qPochhammerInf
      (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) := by
  unfold LerchSums.eta MockTheta.BaileyChain.qPochhammerInf
  congr 1; refine tprod_congr fun n ↦ ?_; rw [pow_succ']

/-- Item (5) of `p5:lem:Psi2-Phi2-eval`: `η(τ/2) η((τ+1)/2) η(2τ) = ζ₄₈ η(τ)³`. -/
private lemma eta_triple {τ : ℂ} (hτ : 0 < τ.im) :
    LerchSums.eta (τ / 2) * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) =
      MockTheta.SeventhOrder.zeta 48 * LerchSums.eta τ ^ 3 := by
  set p : ℂ := cexp (π * I * τ) with hpdef
  have hp : ‖p‖ < 1 := by
    rw [hpdef, Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : ((π : ℂ) * I * τ).re = -π * τ.im := by simp [Complex.mul_re]
    rw [hre]; nlinarith [Real.pi_pos]
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hnp : ‖-p‖ < 1 := by rw [norm_neg]; exact hp
  have e1 : cexp (2 * π * I * τ) = p ^ 2 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp (2 * π * I * (2 * τ)) = p ^ 4 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : cexp (2 * π * I * (τ / 2)) = p := by rw [hpdef]; congr 1; ring
  have e4 : cexp (2 * π * I * ((τ + 1) / 2)) = -p := by
    rw [hpdef, show 2 * π * I * ((τ + 1) / 2) = π * I * τ + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have hA : MockTheta.BaileyChain.qPochhammerInf p p = MockTheta.BaileyChain.qPochhammerInf p (p ^ 2) *
      MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp, show p * p = p ^ 2 by ring]
  have hB : MockTheta.BaileyChain.qPochhammerInf (-p) (-p) = MockTheta.BaileyChain.qPochhammerInf (-p) (p ^ 2) *
      MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hnp, neg_sq, show -p * -p = p ^ 2 by ring]
  have hC : MockTheta.BaileyChain.qPochhammerInf p (p ^ 2) * MockTheta.BaileyChain.qPochhammerInf (-p) (p ^ 2) =
      MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 4) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg hp2, ← pow_mul]
  have hD : MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 2) =
      MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 4) * MockTheta.BaileyChain.qPochhammerInf (p ^ 4) (p ^ 4) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp2, ← pow_mul, ← pow_add]
  rw [eta_poch'' (τ / 2), eta_poch'' ((τ + 1) / 2), eta_poch'' (2 * τ), eta_poch'' τ, e1, e2, e3, e4,
    hA, hB]
  have hx : cexp (2 * π * I * (τ / 2) / 24) * cexp (2 * π * I * ((τ + 1) / 2) / 24) *
      cexp (2 * π * I * (2 * τ) / 24) = MockTheta.SeventhOrder.zeta 48 * cexp (2 * π * I * τ / 24) ^ 3 := by
    rw [MockTheta.SeventhOrder.zeta, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  linear_combination (MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 2) ^ 3) * hx +
    (cexp (2 * π * I * (τ / 2) / 24) * cexp (2 * π * I * ((τ + 1) / 2) / 24) *
      cexp (2 * π * I * (2 * τ) / 24) * MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 2) ^ 2) *
      (congrArg (· * MockTheta.BaileyChain.qPochhammerInf (p ^ 4) (p ^ 4)) hC) +
    (cexp (2 * π * I * (τ / 2) / 24) * cexp (2 * π * I * ((τ + 1) / 2) / 24) *
      cexp (2 * π * I * (2 * τ) / 24) * MockTheta.BaileyChain.qPochhammerInf (p ^ 2) (p ^ 2) ^ 2) * hD.symm


private lemma eta_ne_zero' {τ : ℂ} (hτ : 0 < τ.im) : LerchSums.eta τ ≠ 0 := LerchSums.eta_ne_zero τ hτ

private lemma Psi_vals {τ : ℂ} (hτ : 0 < τ.im) :
    Psi (1 / 6) τ = LerchSums.eta τ ∧ Psi (5 / 6) τ = -LerchSums.eta τ ∧ Psi (1 / 2) τ = 0 := by
  obtain ⟨-, h2, h3, h4, -, h6⟩ := MockTheta.SeventhOrder.innerTheta_props hτ
  refine ⟨h4, ?_, h6⟩
  have := h2 (-(1 / 6))
  rw [h3, h4, show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at this
  exact this

private lemma mPsi_0 {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) (hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) :
    multPref 0 j τ * PsiStar 0 j (1 / 6) τ = 1 / 2 ∧
    multPref 0 j τ * PsiStar 0 j (5 / 6) τ = -(1 / 2) ∧
    multPref 0 j τ * PsiStar 0 j (1 / 2) τ = 0 := by
  obtain ⟨h1, h5, h0⟩ := Psi_vals hτ
  have he := eta_ne_zero' hτ
  have hm : multPref 0 j τ = 1 / (2 * LerchSums.eta τ) := by
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  simp only [PsiStar, ite_true, hm, h1, h5, h0]
  refine ⟨?_, ?_, by ring⟩ <;> field_simp

private lemma mPsi_0' {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) (hj : j = 4 ∨ j = 5) :
    multPref 0 j τ * PsiStar 0 j (1 / 6) τ = 1 / 2 * zeta 8 ∧
    multPref 0 j τ * PsiStar 0 j (5 / 6) τ = -(1 / 2) * zeta 8 ∧
    multPref 0 j τ * PsiStar 0 j (1 / 2) τ = 0 := by
  obtain ⟨h1, h5, h0⟩ := Psi_vals hτ
  have he := eta_ne_zero' hτ
  have hm : multPref 0 j τ = zeta 8 / (2 * LerchSums.eta τ) := by
    rcases hj with rfl | rfl <;> rfl
  simp only [PsiStar, ite_true, hm, h1, h5, h0]
  refine ⟨?_, ?_, by ring⟩ <;> field_simp

private lemma mPsi_1a {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) (hj : j = 0 ∨ j = 1) :
    multPref 1 j τ * PsiStar 1 j 0 τ = zeta 12 ∧
    multPref 1 j τ * PsiStar 1 j (1 / 2) τ = 0 := by
  obtain ⟨-, -, hk, h0, -⟩ := Psi2_eval hτ
  have he := eta_ne_zero' hτ
  have he2 := eta_ne_zero' (show 0 < (2 * τ).im by simp; linarith)
  have hm : multPref 1 j τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 := by
    rcases hj with rfl | rfl <;> rfl
  have hnj : ¬(j = 2 ∨ j = 3) := by rcases hj with rfl | rfl <;> decide
  have hh := hk 0
  simp only [Int.cast_zero, zero_add] at hh
  simp only [PsiStar, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, hnj, hm, h0, hh]
  refine ⟨?_, by ring⟩
  field_simp

private lemma mPsi_1b {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) (hj : j = 2 ∨ j = 3) :
    multPref 1 j τ * PsiStar 1 j (1 / 4) τ =
      1 / 2 * (if j = 2 then zeta 60 ^ (-1 : ℤ) else zeta 60 ^ (-7 : ℤ)) ∧
    multPref 1 j τ * PsiStar 1 j (3 / 4) τ =
      1 / 2 * (if j = 2 then zeta 60 ^ (-1 : ℤ) else zeta 60 ^ (-7 : ℤ)) := by
  obtain ⟨hpar, hper, h4⟩ := Phi2_eval hτ
  have h34 : Phi2 (3 / 4) τ = Phi2 (1 / 4) τ := by
    rw [← hpar, ← hper]; norm_num
  have he := eta_ne_zero' hτ
  have ht := eta_triple hτ
  have hz : zeta 48 ≠ 0 := Complex.exp_ne_zero _
  have hm : multPref 1 j τ = (if j = 2 then zeta 60 ^ (-1 : ℤ) else zeta 60 ^ (-7 : ℤ)) *
      LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) := by
    rcases hj with rfl | rfl <;> rfl
  simp only [PsiStar, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, hj, ite_true, hm, h34,
    h4]
  have key : (zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ *
      LerchSums.eta (τ / 2) = LerchSums.eta τ ^ 2 := by
    generalize LerchSums.eta (2 * τ) = E2 at ht ⊢
    generalize LerchSums.eta (τ / 2) = E1 at ht ⊢
    generalize LerchSums.eta ((τ + 1) / 2) = E3 at ht ⊢
    field_simp
    linear_combination ht
  constructor <;>
  · rw [show ∀ x : ℂ, x * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) *
        ((zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ) =
        x * ((zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ *
          LerchSums.eta (τ / 2)) / (2 * LerchSums.eta τ ^ 2) from fun x => by ring, key]
    field_simp

private lemma mPsi_1c {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) (hj : j = 4 ∨ j = 5) :
    multPref 1 j τ * PsiStar 1 j (1 / 4) τ = 1 / 2 * (zeta 16 * zeta 48) ∧
    multPref 1 j τ * PsiStar 1 j (3 / 4) τ = -(1 / 2) * (zeta 16 * zeta 48) := by
  obtain ⟨hpar, hper, -, -, h4⟩ := Psi2_eval hτ
  have h34 : Psi2 (3 / 4) τ = -Psi2 (1 / 4) τ := by
    have := hper (-(1 / 4))
    rw [hpar, show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] at this
    exact this
  have he := eta_ne_zero' hτ
  have ht := eta_triple hτ
  have hm : multPref 1 j τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) := by
    rcases hj with rfl | rfl <;> rfl
  have hnj : ¬(j = 2 ∨ j = 3) := by rcases hj with rfl | rfl <;> decide
  simp only [PsiStar, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, hnj, hm, h34, h4]
  generalize LerchSums.eta (2 * τ) = E2 at ht ⊢
  generalize LerchSums.eta (τ / 2) = E1 at ht ⊢
  generalize LerchSums.eta ((τ + 1) / 2) = E3 at ht ⊢
  constructor
  · field_simp
    linear_combination (zeta 16) * ht
  · field_simp
    linear_combination (-zeta 16) * ht


private lemma zeta_c (n : ℕ) : zeta n = cexp (2 * π * I / (n : ℂ)) := rfl

private lemma zeta_zpow_c (n : ℕ) (k : ℤ) : zeta n ^ k = cexp (k * (2 * π * I / (n : ℂ))) := by
  rw [zeta_c, Complex.exp_int_mul]

private lemma cmul_eq (r rr X Y : ℂ) (N : ℤ) (e : ℕ) (hr : rr = r * (-1) ^ e)
    (h : X = Y + N * (2 * π * I) + e * (π * I)) : r * cexp X = rr * cexp Y := by
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, hr,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]; ring

private lemma cmul_eq1 (r rr X : ℂ) (N : ℤ) (e : ℕ) (hr : rr = r * (-1) ^ e)
    (h : X = N * (2 * π * I) + e * (π * I)) : r * cexp X = rr := by
  have := cmul_eq r rr X 0 N e hr (by rw [h]; ring)
  rwa [Complex.exp_zero, mul_one] at this

set_option linter.style.longLine false in
private lemma ledger_0_0 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 0 0 τ *
      (-((kappaList 0 0 0).map fun e ↦ Rab e.1 (secondIdx 0 0 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 0 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 0 e.2 τ)).sum +
        ((kappaList 0 0 1).map fun e ↦ Rab e.1 (secondIdx 0 0 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 0 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 0 e.2 τ)).sum) =
      G51 τ 0 := by
  rw [show kappaList 0 0 0 = [(9 / 30, 1 / 2), (19 / 30, 5 / 6), (29 / 30, 1 / 6)] from rfl,
    show secondIdx 0 0 0 = 5 / 2 from rfl,
    show twoTheta 0 0 0 = -1 from rfl,
    show kappaList 0 0 1 = [(1 / 30, 1 / 6), (11 / 30, 5 / 6), (21 / 30, 1 / 2)] from rfl,
    show secondIdx 0 0 1 = 5 / 2 from rfl,
    show twoTheta 0 0 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB, hpC⟩ := mPsi_0 hτ 0 (by decide)
  have hR1 := R_reflect hτ (19 / 30) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 19 / 30 = 11 / 30 by norm_num] at hR1
  have hR2 := R_reflect hτ (29 / 30) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 29 / 30 = 1 / 30 by norm_num] at hR2
  have hR3 := R_direct hτ (1 / 30) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR4 := R_direct hτ (11 / 30) (5 / 2) (5 / 2) (0) (by norm_num)
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((19 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 12 ^ (-1 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((19 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((19 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-4) 1 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((11 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 12 ^ (-1 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((11 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((11 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 1 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((29 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 12 := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((29 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((29 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-5) 0 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((1 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 12 := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((1 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((1 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (9 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((-1 : ℂ) * Rab (19 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR1 +
    ((-1 : ℂ) * Rab (29 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR2 +
    ((1 : ℂ) * Rab (1 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR3 +
    ((1 : ℂ) * Rab (11 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR4 +
    ((1 : ℂ) * Rab (21 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    (Rab (11 / 30) (5 / 2) (30 * τ)) * hE1 +
    (Rab (11 / 30) (5 / 2) (30 * τ)) * hE4 +
    (Rab (1 / 30) (5 / 2) (30 * τ)) * hE2 +
    (Rab (1 / 30) (5 / 2) (30 * τ)) * hE3

set_option linter.style.longLine false in
private lemma ledger_0_1 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 0 1 τ *
      (-((kappaList 0 1 0).map fun e ↦ Rab e.1 (secondIdx 0 1 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 1 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 1 e.2 τ)).sum +
        ((kappaList 0 1 1).map fun e ↦ Rab e.1 (secondIdx 0 1 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 1 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 1 e.2 τ)).sum) =
      G51 τ 1 := by
  rw [show kappaList 0 1 0 = [(7 / 30, 5 / 6), (17 / 30, 1 / 6), (27 / 30, 1 / 2)] from rfl,
    show secondIdx 0 1 0 = 5 / 2 from rfl,
    show twoTheta 0 1 0 = -1 from rfl,
    show kappaList 0 1 1 = [(3 / 30, 1 / 2), (13 / 30, 1 / 6), (23 / 30, 5 / 6)] from rfl,
    show secondIdx 0 1 1 = 5 / 2 from rfl,
    show twoTheta 0 1 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB, hpC⟩ := mPsi_0 hτ 1 (by decide)
  have hR1 := R_reflect hτ (7 / 30) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 7 / 30 = 23 / 30 by norm_num] at hR1
  have hR2 := R_reflect hτ (17 / 30) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 17 / 30 = 13 / 30 by norm_num] at hR2
  have hR3 := R_direct hτ (13 / 30) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR4 := R_direct hτ (23 / 30) (5 / 2) (5 / 2) (0) (by norm_num)
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((7 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 12 ^ (-1 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((7 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((7 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-2) 1 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((23 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 12 ^ (-1 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((23 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((23 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 1 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((17 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 12 := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((17 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((17 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-3) 0 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((13 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 12 := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((13 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((13 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (7 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR1 +
    ((-1 : ℂ) * Rab (17 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR2 +
    ((-1 : ℂ) * Rab (27 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (3 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (13 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR3 +
    ((1 : ℂ) * Rab (23 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR4 +
    (Rab (23 / 30) (5 / 2) (30 * τ)) * hE1 +
    (Rab (23 / 30) (5 / 2) (30 * τ)) * hE4 +
    (Rab (13 / 30) (5 / 2) (30 * τ)) * hE2 +
    (Rab (13 / 30) (5 / 2) (30 * τ)) * hE3

set_option linter.style.longLine false in
private lemma ledger_0_2 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 0 2 τ *
      (-((kappaList 0 2 0).map fun e ↦ Rab e.1 (secondIdx 0 2 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 2 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 2 e.2 τ)).sum +
        ((kappaList 0 2 1).map fun e ↦ Rab e.1 (secondIdx 0 2 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 2 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 2 e.2 τ)).sum) =
      G51 τ 2 := by
  rw [show kappaList 0 2 0 = [(1 / 60, 1 / 6), (21 / 60, 1 / 2), (41 / 60, 5 / 6)] from rfl,
    show secondIdx 0 2 0 = 5 from rfl,
    show twoTheta 0 2 0 = 1 from rfl,
    show kappaList 0 2 1 = [(9 / 60, 1 / 2), (29 / 60, 1 / 6), (49 / 60, 5 / 6)] from rfl,
    show secondIdx 0 2 1 = 15 from rfl,
    show twoTheta 0 2 1 = 9 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB, hpC⟩ := mPsi_0 hτ 2 (by decide)
  have hR1 := R_reflect hτ (1 / 60) (5) (0) (5) (by norm_num)
  rw [show (1 : ℝ) - 1 / 60 = 59 / 60 by norm_num] at hR1
  have hR2 := R_reflect hτ (41 / 60) (5) (0) (5) (by norm_num)
  rw [show (1 : ℝ) - 41 / 60 = 19 / 60 by norm_num] at hR2
  have hR3 := R_direct hτ (29 / 60) (15) (0) (15) (by norm_num)
  have hR4 := R_direct hτ (49 / 60) (15) (0) (15) (by norm_num)
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((1 / 60 : ℝ) : ℂ) * (((5 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((1 / 60 : ℝ) : ℂ) * (((5 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((1 / 60 : ℝ) : ℂ) * (((5 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-3) 0 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-7) 1 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((49 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((49 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((49 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-9) 1 (by norm_num) (by push_cast; ring)
  simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (1 / 60) (5) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR1 +
    ((-1 : ℂ) * Rab (21 / 60) (5) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((-1 : ℂ) * Rab (41 / 60) (5) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR2 +
    ((1 : ℂ) * Rab (9 / 60) (15) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (29 / 60) (15) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR3 +
    ((1 : ℂ) * Rab (49 / 60) (15) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((9 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR4 +
    (Rab (59 / 60) (0) (30 * τ)) * hE1 +
    (Rab (19 / 60) (0) (30 * τ)) * hE2 +
    (Rab (29 / 60) (0) (30 * τ)) * hE3 +
    (Rab (49 / 60) (0) (30 * τ)) * hE4

set_option linter.style.longLine false in
private lemma ledger_0_3 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 0 3 τ *
      (-((kappaList 0 3 0).map fun e ↦ Rab e.1 (secondIdx 0 3 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 3 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 3 e.2 τ)).sum +
        ((kappaList 0 3 1).map fun e ↦ Rab e.1 (secondIdx 0 3 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 3 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 3 e.2 τ)).sum) =
      G51 τ 3 := by
  rw [show kappaList 0 3 0 = [(17 / 60, 5 / 6), (37 / 60, 1 / 6), (57 / 60, 1 / 2)] from rfl,
    show secondIdx 0 3 0 = 15 from rfl,
    show twoTheta 0 3 0 = -3 from rfl,
    show kappaList 0 3 1 = [(13 / 60, 5 / 6), (33 / 60, 1 / 2), (53 / 60, 1 / 6)] from rfl,
    show secondIdx 0 3 1 = 25 from rfl,
    show twoTheta 0 3 1 = 13 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB, hpC⟩ := mPsi_0 hτ 3 (by decide)
  have hR1 := R_reflect hτ (17 / 60) (15) (0) (15) (by norm_num)
  rw [show (1 : ℝ) - 17 / 60 = 43 / 60 by norm_num] at hR1
  have hR2 := R_reflect hτ (37 / 60) (15) (0) (15) (by norm_num)
  rw [show (1 : ℝ) - 37 / 60 = 23 / 60 by norm_num] at hR2
  have hR3 := R_direct hτ (13 / 60) (25) (0) (25) (by norm_num)
  have hR4 := R_direct hτ (53 / 60) (25) (0) (25) (by norm_num)
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-6) 1 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((37 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * (-cexp (-2 * π * I * (((37 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((37 / 60 : ℝ) : ℂ) * (((15 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-10) 1 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((13 / 60 : ℝ) : ℂ) * (((25 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2)) * cexp (-2 * π * I * (((13 / 60 : ℝ) : ℂ) * (((25 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((13 / 60 : ℝ) : ℂ) * (((25 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((25 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((25 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((25 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-21) 0 (by norm_num) (by push_cast; ring)
  simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (17 / 60) (15) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR1 +
    ((-1 : ℂ) * Rab (37 / 60) (15) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR2 +
    ((-1 : ℂ) * Rab (57 / 60) (15) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((-3 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (13 / 60) (25) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2))) * hR3 +
    ((1 : ℂ) * Rab (33 / 60) (25) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (53 / 60) (25) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((13 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2)) * hR4 +
    (Rab (43 / 60) (0) (30 * τ)) * hE1 +
    (Rab (23 / 60) (0) (30 * τ)) * hE2 +
    (Rab (13 / 60) (0) (30 * τ)) * hE3 +
    (Rab (53 / 60) (0) (30 * τ)) * hE4

set_option linter.style.longLine false in
private lemma ledger_0_4 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 0 4 τ *
      (-((kappaList 0 4 0).map fun e ↦ Rab e.1 (secondIdx 0 4 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 4 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 4 e.2 τ)).sum +
        ((kappaList 0 4 1).map fun e ↦ Rab e.1 (secondIdx 0 4 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 4 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 4 e.2 τ)).sum) =
      G51 τ 4 := by
  rw [show kappaList 0 4 0 = [(1 / 60, 1 / 6), (21 / 60, 1 / 2), (41 / 60, 5 / 6)] from rfl,
    show secondIdx 0 4 0 = 5 / 2 from rfl,
    show twoTheta 0 4 0 = -1 from rfl,
    show kappaList 0 4 1 = [(9 / 60, 1 / 2), (29 / 60, 1 / 6), (49 / 60, 5 / 6)] from rfl,
    show secondIdx 0 4 1 = 5 / 2 from rfl,
    show twoTheta 0 4 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB, hpC⟩ := mPsi_0' hτ 4 (by decide)
  have hR1 := R_reflect hτ (1 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 1 / 60 = 59 / 60 by norm_num] at hR1
  have hR2 := R_reflect hτ (41 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 41 / 60 = 19 / 60 by norm_num] at hR2
  have hR3 := R_direct hτ (29 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR4 := R_direct hτ (49 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * (-cexp (-2 * π * I * (((1 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 24 ^ (-1 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * (-cexp (-2 * π * I * (((1 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((1 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-4) 1 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * cexp (-2 * π * I * (((49 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 24 := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * cexp (-2 * π * I * (((49 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((49 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 1 (by norm_num) (by push_cast; ring)
  simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (1 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8)) * hR1 +
    ((-1 : ℂ) * Rab (21 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((-1 : ℂ) * Rab (41 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8)) * hR2 +
    ((1 : ℂ) * Rab (9 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (29 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8)) * hR3 +
    ((1 : ℂ) * Rab (49 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8)) * hR4 +
    (Rab (59 / 60) (5 / 2) (30 * τ)) * hE1 +
    (Rab (19 / 60) (5 / 2) (30 * τ)) * hE2 +
    (Rab (29 / 60) (5 / 2) (30 * τ)) * hE3 +
    (Rab (49 / 60) (5 / 2) (30 * τ)) * hE4

set_option linter.style.longLine false in
private lemma ledger_0_5 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 0 5 τ *
      (-((kappaList 0 5 0).map fun e ↦ Rab e.1 (secondIdx 0 5 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 5 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 5 e.2 τ)).sum +
        ((kappaList 0 5 1).map fun e ↦ Rab e.1 (secondIdx 0 5 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 0 5 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 0 5 e.2 τ)).sum) =
      G51 τ 5 := by
  rw [show kappaList 0 5 0 = [(17 / 60, 5 / 6), (37 / 60, 1 / 6), (57 / 60, 1 / 2)] from rfl,
    show secondIdx 0 5 0 = 5 / 2 from rfl,
    show twoTheta 0 5 0 = -1 from rfl,
    show kappaList 0 5 1 = [(13 / 60, 5 / 6), (33 / 60, 1 / 2), (53 / 60, 1 / 6)] from rfl,
    show secondIdx 0 5 1 = 5 / 2 from rfl,
    show twoTheta 0 5 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB, hpC⟩ := mPsi_0' hτ 5 (by decide)
  have hR1 := R_reflect hτ (17 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 17 / 60 = 43 / 60 by norm_num] at hR1
  have hR2 := R_reflect hτ (37 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 37 / 60 = 23 / 60 by norm_num] at hR2
  have hR3 := R_direct hτ (13 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR4 := R_direct hτ (53 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-2) 1 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * (-cexp (-2 * π * I * (((37 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * zeta 24 ^ (-1 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * (-cexp (-2 * π * I * (((37 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((37 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-3) 0 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * cexp (-2 * π * I * (((13 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 24 := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8) * cexp (-2 * π * I * (((13 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((13 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 1 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 8 * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (17 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8)) * hR1 +
    ((-1 : ℂ) * Rab (37 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8)) * hR2 +
    ((-1 : ℂ) * Rab (57 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (13 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((5 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * zeta 8)) * hR3 +
    ((1 : ℂ) * Rab (33 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (53 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 6 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 8)) * hR4 +
    (Rab (43 / 60) (5 / 2) (30 * τ)) * hE1 +
    (Rab (23 / 60) (5 / 2) (30 * τ)) * hE2 +
    (Rab (13 / 60) (5 / 2) (30 * τ)) * hE3 +
    (Rab (53 / 60) (5 / 2) (30 * τ)) * hE4

set_option linter.style.longLine false in
private lemma ledger_1_0 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 1 0 τ *
      (-((kappaList 1 0 0).map fun e ↦ Rab e.1 (secondIdx 1 0 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 0 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 0 e.2 τ)).sum +
        ((kappaList 1 0 1).map fun e ↦ Rab e.1 (secondIdx 1 0 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 0 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 0 e.2 τ)).sum) =
      G52 τ 0 := by
  rw [show kappaList 1 0 0 = [(1 / 30, 0), (16 / 30, 1 / 2)] from rfl,
    show secondIdx 1 0 0 = 5 / 2 from rfl,
    show twoTheta 1 0 0 = -1 from rfl,
    show kappaList 1 0 1 = [(4 / 30, 1 / 2), (19 / 30, 0)] from rfl,
    show secondIdx 1 0 1 = 5 / 2 from rfl,
    show twoTheta 1 0 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpC⟩ := mPsi_1a hτ 0 (by decide)
  have hR1 := R_direct hτ (1 / 30) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR2 := R_reflect hτ (19 / 30) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 19 / 30 = 11 / 30 by norm_num] at hR2
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * cexp (-2 * π * I * (((1 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = -(1 : ℂ) * zeta 12 := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * cexp (-2 * π * I * (((1 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 : ℂ)) * (cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 12 * cexp (-2 * π * I * (((1 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE2 : (1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * (-cexp (-2 * π * I * (((19 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = -(1 : ℂ) * zeta 12 ^ (-1 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * (-cexp (-2 * π * I * (((19 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 : ℂ)) * (cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 12 * cexp (-2 * π * I * (((19 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-3) 0 (by norm_num) (by push_cast; ring)
  simp only [G52, G51, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (1 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12)) * hR1 +
    ((-1 : ℂ) * Rab (16 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (4 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (19 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12)) * hR2 +
    (Rab (1 / 30) (5 / 2) (30 * τ)) * hE1 +
    (Rab (11 / 30) (5 / 2) (30 * τ)) * hE2

set_option linter.style.longLine false in
private lemma ledger_1_1 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 1 1 τ *
      (-((kappaList 1 1 0).map fun e ↦ Rab e.1 (secondIdx 1 1 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 1 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 1 e.2 τ)).sum +
        ((kappaList 1 1 1).map fun e ↦ Rab e.1 (secondIdx 1 1 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 1 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 1 e.2 τ)).sum) =
      G52 τ 1 := by
  rw [show kappaList 1 1 0 = [(13 / 30, 0), (28 / 30, 1 / 2)] from rfl,
    show secondIdx 1 1 0 = 5 / 2 from rfl,
    show twoTheta 1 1 0 = -1 from rfl,
    show kappaList 1 1 1 = [(7 / 30, 0), (22 / 30, 1 / 2)] from rfl,
    show secondIdx 1 1 1 = 5 / 2 from rfl,
    show twoTheta 1 1 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpC⟩ := mPsi_1a hτ 1 (by decide)
  have hR1 := R_direct hτ (13 / 30) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR2 := R_reflect hτ (7 / 30) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 7 / 30 = 23 / 30 by norm_num] at hR2
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * cexp (-2 * π * I * (((13 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = -(1 : ℂ) * zeta 12 := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * cexp (-2 * π * I * (((13 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 : ℂ)) * (cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 12 * cexp (-2 * π * I * (((13 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE2 : (1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * (-cexp (-2 * π * I * (((7 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = -(1 : ℂ) * zeta 12 ^ (-1 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12) * (-cexp (-2 * π * I * (((7 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 : ℂ)) * (cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 12 * cexp (-2 * π * I * (((7 / 30 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-1) 0 (by norm_num) (by push_cast; ring)
  simp only [G52, G51, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (13 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12)) * hR1 +
    ((-1 : ℂ) * Rab (28 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    ((1 : ℂ) * Rab (7 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((0 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (zeta 12)) * hR2 +
    ((1 : ℂ) * Rab (22 / 30) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 2 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpC +
    (Rab (13 / 30) (5 / 2) (30 * τ)) * hE1 +
    (Rab (23 / 30) (5 / 2) (30 * τ)) * hE2

set_option linter.style.longLine false in
private lemma ledger_1_2 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 1 2 τ *
      (-((kappaList 1 2 0).map fun e ↦ Rab e.1 (secondIdx 1 2 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 2 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 2 e.2 τ)).sum +
        ((kappaList 1 2 1).map fun e ↦ Rab e.1 (secondIdx 1 2 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 2 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 2 e.2 τ)).sum) =
      G52 τ 2 := by
  rw [show kappaList 1 2 0 = [(29 / 60, 3 / 4), (59 / 60, 1 / 4)] from rfl,
    show secondIdx 1 2 0 = 1 from rfl,
    show twoTheta 1 2 0 = 0 from rfl,
    show kappaList 1 2 1 = [(11 / 60, 3 / 4), (41 / 60, 1 / 4)] from rfl,
    show secondIdx 1 2 1 = 4 from rfl,
    show twoTheta 1 2 1 = 2 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB⟩ := mPsi_1b hτ 2 (by decide)
  rw [if_pos rfl] at hpA hpB
  have hR1 := R_direct hτ (29 / 60) (1) (0) (1) (by norm_num)
  have hR2 := R_direct hτ (59 / 60) (1) (0) (1) (by norm_num)
  have hR3 := R_reflect hτ (11 / 60) (4) (0) (4) (by norm_num)
  rw [show (1 : ℝ) - 11 / 60 = 49 / 60 by norm_num] at hR3
  have hR4 := R_reflect hτ (41 / 60) (4) (0) (4) (by norm_num)
  rw [show (1 : ℝ) - 41 / 60 = 19 / 60 by norm_num] at hR4
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-1 : ℤ) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-1) 1 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * cexp (-2 * π * I * (((59 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * cexp (-2 * π * I * (((59 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-1 : ℤ) * cexp (-2 * π * I * (((59 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-1) 0 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * (-cexp (-2 * π * I * (((11 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * (-cexp (-2 * π * I * (((11 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-1 : ℤ) * cexp (-2 * π * I * (((11 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ)) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-1 : ℤ) * cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-3) 1 (by norm_num) (by push_cast; ring)
  simp only [G52, G51, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (29 / 60) (1) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ))) * hR1 +
    ((-1 : ℂ) * Rab (59 / 60) (1) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ))) * hR2 +
    ((1 : ℂ) * Rab (11 / 60) (4) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ))) * hR3 +
    ((1 : ℂ) * Rab (41 / 60) (4) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-1 : ℤ))) * hR4 +
    (Rab (29 / 60) (0) (30 * τ)) * hE1 +
    (Rab (59 / 60) (0) (30 * τ)) * hE2 +
    (Rab (49 / 60) (0) (30 * τ)) * hE3 +
    (Rab (19 / 60) (0) (30 * τ)) * hE4

set_option linter.style.longLine false in
private lemma ledger_1_3 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 1 3 τ *
      (-((kappaList 1 3 0).map fun e ↦ Rab e.1 (secondIdx 1 3 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 3 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 3 e.2 τ)).sum +
        ((kappaList 1 3 1).map fun e ↦ Rab e.1 (secondIdx 1 3 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 3 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 3 e.2 τ)).sum) =
      G52 τ 3 := by
  rw [show kappaList 1 3 0 = [(23 / 60, 1 / 4), (53 / 60, 3 / 4)] from rfl,
    show secondIdx 1 3 0 = 1 from rfl,
    show twoTheta 1 3 0 = 0 from rfl,
    show kappaList 1 3 1 = [(17 / 60, 1 / 4), (47 / 60, 3 / 4)] from rfl,
    show secondIdx 1 3 1 = 4 from rfl,
    show twoTheta 1 3 1 = 2 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB⟩ := mPsi_1b hτ 3 (by decide)
  rw [if_neg (by decide)] at hpA hpB
  have hR1 := R_direct hτ (23 / 60) (1) (0) (1) (by norm_num)
  have hR2 := R_direct hτ (53 / 60) (1) (0) (1) (by norm_num)
  have hR3 := R_reflect hτ (17 / 60) (4) (0) (4) (by norm_num)
  rw [show (1 : ℝ) - 17 / 60 = 43 / 60 by norm_num] at hR3
  have hR4 := R_reflect hτ (47 / 60) (4) (0) (4) (by norm_num)
  rw [show (1 : ℝ) - 47 / 60 = 13 / 60 by norm_num] at hR4
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * cexp (-2 * π * I * (((23 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * cexp (-2 * π * I * (((23 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-7 : ℤ) * cexp (-2 * π * I * (((23 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-1) 1 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-7 : ℤ) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-1) 0 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-7 : ℤ) * cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-1) 0 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * (-cexp (-2 * π * I * (((47 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (1 / 2 : ℂ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ)) * (-cexp (-2 * π * I * (((47 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 60 ^ (-7 : ℤ) * cexp (-2 * π * I * (((47 / 60 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [← Complex.exp_add]
    exact cmul_eq1 _ _ _ (-3) 1 (by norm_num) (by push_cast; ring)
  simp only [G52, G51, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (23 / 60) (1) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ))) * hR1 +
    ((-1 : ℂ) * Rab (53 / 60) (1) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((0 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ))) * hR2 +
    ((1 : ℂ) * Rab (17 / 60) (4) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ))) * hR3 +
    ((1 : ℂ) * Rab (47 / 60) (4) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((2 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * zeta 60 ^ (-7 : ℤ))) * hR4 +
    (Rab (23 / 60) (0) (30 * τ)) * hE1 +
    (Rab (53 / 60) (0) (30 * τ)) * hE2 +
    (Rab (43 / 60) (0) (30 * τ)) * hE3 +
    (Rab (13 / 60) (0) (30 * τ)) * hE4

set_option linter.style.longLine false in
private lemma ledger_1_4 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 1 4 τ *
      (-((kappaList 1 4 0).map fun e ↦ Rab e.1 (secondIdx 1 4 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 4 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 4 e.2 τ)).sum +
        ((kappaList 1 4 1).map fun e ↦ Rab e.1 (secondIdx 1 4 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 4 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 4 e.2 τ)).sum) =
      G52 τ 4 := by
  rw [show kappaList 1 4 0 = [(29 / 60, 3 / 4), (59 / 60, 1 / 4)] from rfl,
    show secondIdx 1 4 0 = 5 / 2 from rfl,
    show twoTheta 1 4 0 = -1 from rfl,
    show kappaList 1 4 1 = [(11 / 60, 3 / 4), (41 / 60, 1 / 4)] from rfl,
    show secondIdx 1 4 1 = 5 / 2 from rfl,
    show twoTheta 1 4 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB⟩ := mPsi_1c hτ 4 (by decide)
  have hR1 := R_direct hτ (29 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR2 := R_direct hτ (59 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR3 := R_reflect hτ (11 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 11 / 60 = 49 / 60 by norm_num] at hR3
  have hR4 := R_reflect hτ (41 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 41 / 60 = 19 / 60 by norm_num] at hR4
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((29 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-1) 1 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((59 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) * zeta 24 ^ (-1 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((59 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((59 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((11 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) * zeta 24 := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((11 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((11 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-1) 1 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((41 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-3) 0 (by norm_num) (by push_cast; ring)
  simp only [G52, G51, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (29 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48))) * hR1 +
    ((-1 : ℂ) * Rab (59 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48))) * hR2 +
    ((1 : ℂ) * Rab (11 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48))) * hR3 +
    ((1 : ℂ) * Rab (41 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48))) * hR4 +
    (Rab (29 / 60) (5 / 2) (30 * τ)) * hE1 +
    (Rab (59 / 60) (5 / 2) (30 * τ)) * hE2 +
    (Rab (49 / 60) (5 / 2) (30 * τ)) * hE3 +
    (Rab (19 / 60) (5 / 2) (30 * τ)) * hE4

set_option linter.style.longLine false in
private lemma ledger_1_5 {τ : ℂ} (hτ : 0 < τ.im) :
    multPref 1 5 τ *
      (-((kappaList 1 5 0).map fun e ↦ Rab e.1 (secondIdx 1 5 0) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 5 0 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 5 e.2 τ)).sum +
        ((kappaList 1 5 1).map fun e ↦ Rab e.1 (secondIdx 1 5 1) (30 * τ) *
          (cexp (2 * π * I * ((e.2 * ((twoTheta 1 5 1 : ℝ) / 2) : ℝ) : ℂ)) *
            PsiStar 1 5 e.2 τ)).sum) =
      G52 τ 5 := by
  rw [show kappaList 1 5 0 = [(23 / 60, 1 / 4), (53 / 60, 3 / 4)] from rfl,
    show secondIdx 1 5 0 = 5 / 2 from rfl,
    show twoTheta 1 5 0 = -1 from rfl,
    show kappaList 1 5 1 = [(17 / 60, 1 / 4), (47 / 60, 3 / 4)] from rfl,
    show secondIdx 1 5 1 = 5 / 2 from rfl,
    show twoTheta 1 5 1 = 1 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  obtain ⟨hpA, hpB⟩ := mPsi_1c hτ 5 (by decide)
  have hR1 := R_direct hτ (23 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR2 := R_direct hτ (53 / 60) (5 / 2) (5 / 2) (0) (by norm_num)
  have hR3 := R_reflect hτ (17 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 17 / 60 = 43 / 60 by norm_num] at hR3
  have hR4 := R_reflect hτ (47 / 60) (5 / 2) (5 / 2) (5) (by norm_num)
  rw [show (1 : ℝ) - 47 / 60 = 13 / 60 by norm_num] at hR4
  have hE1 : (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((23 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) * zeta 24 ^ (-1 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((23 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((23 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (0) 0 (by norm_num) (by push_cast; ring)
  have hE2 : (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = -(1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ) := by
    rw [show (-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((53 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-1) 1 (by norm_num) (by push_cast; ring)
  have hE3 : (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ) := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (-(1 / 2 : ℂ)) * (cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((17 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_zpow_c]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-1) 0 (by norm_num) (by push_cast; ring)
  have hE4 : (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((47 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = -(1 / 2 : ℂ) * zeta 24 := by
    rw [show (1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48)) * (-cexp (-2 * π * I * (((47 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) = (1 / 2 : ℂ) * (cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * zeta 16 * zeta 48 * cexp (-2 * π * I * (((47 / 60 : ℝ) : ℂ) * (((5 / 2 : ℝ) : ℂ) + ((5 / 2 : ℝ) : ℂ))))) by ring]
    simp only [zeta_c]
    simp only [← Complex.exp_add]
    exact cmul_eq _ _ _ _ (-4) 1 (by norm_num) (by push_cast; ring)
  simp only [G52, G51, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination ((-1 : ℂ) * Rab (23 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((-1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48))) * hR1 +
    ((-1 : ℂ) * Rab (53 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((-1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48))) * hR2 +
    ((1 : ℂ) * Rab (17 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpA +
    ((1 : ℂ) * cexp (2 * π * I * (((1 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (1 / 2 * (zeta 16 * zeta 48))) * hR3 +
    ((1 : ℂ) * Rab (47 / 60) (5 / 2) (30 * τ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ))) * hpB +
    ((1 : ℂ) * cexp (2 * π * I * (((3 / 4 : ℝ) * (((1 : ℤ) : ℝ) / 2) : ℝ) : ℂ)) * (-(1 / 2) * (zeta 16 * zeta 48))) * hR4 +
    (Rab (23 / 60) (5 / 2) (30 * τ)) * hE1 +
    (Rab (53 / 60) (5 / 2) (30 * τ)) * hE2 +
    (Rab (43 / 60) (5 / 2) (30 * τ)) * hE3 +
    (Rab (13 / 60) (5 / 2) (30 * τ)) * hE4

/-! ### Row 6.6.11: Phase ledger (`p5:lem:phase-ledger`) -/

/-- **Lemma 6.6.11** (`p5:lem:phase-ledger`). Direct and reflection normalisation rules for
`R_{κ, s}`, and evaluation of the `β`-sum ledger `m (-∑_{P₀(c₁)} R Ξ + ∑_{P₀(c₂)} R Ξ)`
to `G_{5, 1}` (for `i = 0`) and `G_{5, 2} = -G_{5, 1}` (for `i = 1`). -/
theorem phase_ledger {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ (κ s t : ℝ) (m : ℤ), s - t = m →
      Rab κ s (30 * τ) = cexp (-2 * π * I * (κ * (s - t) : ℂ)) * Rab κ t (30 * τ)) ∧
    (∀ (κ s t : ℝ) (m : ℤ), s + t = m →
      Rab κ s (30 * τ) = -cexp (-2 * π * I * (κ * (s + t) : ℂ)) * Rab (1 - κ) t (30 * τ)) ∧
    (∀ (i : Fin 2) (j : Fin 6) (P₁ P₂ : Finset (Fin 2 → ℝ)),
      (∀ μ₀ ∈ P₁,
        (∃ n : Fin 2 → ℤ, μ₀ = dataA i j + fun k ↦ (n k : ℝ)) ∧
        0 ≤ B5 i (cVec1 i) μ₀ / (2 * Q5 i (cVec1 i)) ∧
        B5 i (cVec1 i) μ₀ / (2 * Q5 i (cVec1 i)) < 1) →
      (∀ n : Fin 2 → ℤ,
        let μ : Fin 2 → ℝ := dataA i j + fun k ↦ (n k : ℝ)
        0 ≤ B5 i (cVec1 i) μ / (2 * Q5 i (cVec1 i)) →
        B5 i (cVec1 i) μ / (2 * Q5 i (cVec1 i)) < 1 →
        ∃! p : {μ₀ // μ₀ ∈ P₁} × {ξ : Fin 2 → ℤ // B5 i (cVec1 i) (fun k ↦ (ξ k : ℝ)) = 0},
          μ = p.1.1 + fun k ↦ (p.2.1 k : ℝ)) →
      (∀ μ₀ ∈ P₂,
        (∃ n : Fin 2 → ℤ, μ₀ = dataA i j + fun k ↦ (n k : ℝ)) ∧
        0 ≤ B5 i (cVec2 i) μ₀ / (2 * Q5 i (cVec2 i)) ∧
        B5 i (cVec2 i) μ₀ / (2 * Q5 i (cVec2 i)) < 1) →
      (∀ n : Fin 2 → ℤ,
        let μ : Fin 2 → ℝ := dataA i j + fun k ↦ (n k : ℝ)
        0 ≤ B5 i (cVec2 i) μ / (2 * Q5 i (cVec2 i)) →
        B5 i (cVec2 i) μ / (2 * Q5 i (cVec2 i)) < 1 →
        ∃! p : {μ₀ // μ₀ ∈ P₂} × {ξ : Fin 2 → ℤ // B5 i (cVec2 i) (fun k ↦ (ξ k : ℝ)) = 0},
          μ = p.1.1 + fun k ↦ (p.2.1 k : ℝ)) →
      multPref i j τ *
          (-(∑ μ₀ ∈ P₁,
              Rab (B5 i (cVec1 i) μ₀ / (2 * Q5 i (cVec1 i))) (-B5 i (cVec1 i) (dataB i j))
                  (30 * τ) *
                innerXi i (cVec1 i) μ₀ (dataB i j) τ) +
            ∑ μ₀ ∈ P₂,
              Rab (B5 i (cVec2 i) μ₀ / (2 * Q5 i (cVec2 i))) (-B5 i (cVec2 i) (dataB i j))
                  (30 * τ) *
                innerXi i (cVec2 i) μ₀ (dataB i j) τ) =
        if i = 0 then G51 τ j else G52 τ j) := by
  refine ⟨fun κ s t m h => R_direct hτ κ s t m h, fun κ s t m h => R_reflect hτ κ s t m h, ?_⟩
  intro i j P₁ P₂ h11 h12 h21 h22
  have e1 := ledger_sum i j 0 hτ P₁ ⟨h11, h12⟩
  have e2 := ledger_sum i j 1 hτ P₂ ⟨h21, h22⟩
  rw [show cVec i 0 = cVec1 i from rfl] at e1
  rw [show cVec i 1 = cVec2 i from rfl] at e2
  rw [e1, e2]
  clear e1 e2 h11 h12 h21 h22
  match i, j with
  | 0, 0 => exact ledger_0_0 hτ
  | 0, 1 => exact ledger_0_1 hτ
  | 0, 2 => exact ledger_0_2 hτ
  | 0, 3 => exact ledger_0_3 hτ
  | 0, 4 => exact ledger_0_4 hτ
  | 0, 5 => exact ledger_0_5 hτ
  | 1, 0 => exact ledger_1_0 hτ
  | 1, 1 => exact ledger_1_1 hτ
  | 1, 2 => exact ledger_1_2 hτ
  | 1, 3 => exact ledger_1_3 hτ
  | 1, 4 => exact ledger_1_4 hτ
  | 1, 5 => exact ledger_1_5 hτ

open MockTheta.LerchSums (betaFn)
open MockTheta.IndefiniteTheta (IndefForm coneCQ quadForm bilinForm)

private lemma B5_xy' (i : Fin 2) (x y : Fin 2 → ℝ) :
    B5 i x y = 5 * x 0 * y 0 - (if i = 0 then 2 else 3) * x 1 * y 1 := by
  fin_cases i <;>
    simp [B5, MockTheta.IndefiniteTheta.bilinForm, matOf, A1, A2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

private lemma Q5_x' (i : Fin 2) (x : Fin 2 → ℝ) :
    Q5 i x = (5 * x 0 ^ 2 - (if i = 0 then 2 else 3) * x 1 ^ 2) / 2 := by
  fin_cases i <;>
    simp [Q5, MockTheta.IndefiniteTheta.quadForm, matOf, A1, A2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- The indefinite form `A_i` as a `IndefiniteTheta.IndefForm`. -/
private noncomputable def A5form (i : Fin 2) : IndefForm 2 where
  A := matOf i
  isSymm := by fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> rfl)
  det_ne_zero := by fin_cases i <;> decide
  exists_neg := ⟨![0, 1], by
    change Q5 i ![0, 1] < 0
    rw [Q5_x']; split_ifs <;> norm_num⟩
  max_neg_dim := by
    intro V hV
    by_contra hgt
    have hle : Module.finrank ℝ V ≤ Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le V
    have hfin2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    have heq : Module.finrank ℝ V = Module.finrank ℝ (Fin 2 → ℝ) := by omega
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq heq
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ V := by rw [htop]; trivial
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hneg := hV _ hmem hne
    change Q5 i ![1, 0] < 0 at hneg
    rw [Q5_x'] at hneg; simp at hneg; linarith

private lemma A5form_Q (i : Fin 2) (x : Fin 2 → ℝ) : (A5form i).Q x = Q5 i x := rfl
private lemma A5form_B (i : Fin 2) (x y : Fin 2 → ℝ) : (A5form i).B x y = B5 i x y := rfl

private lemma Q5_cVec (i cIdx : Fin 2) : Q5 i (cVec i cIdx) = -15 := by
  rw [Q5_x']; fin_cases i <;> fin_cases cIdx <;>
    simp [cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2] <;> norm_num

private lemma cVec_mem (i cIdx : Fin 2) : cVec i cIdx ∈ coneCQ (A5form i).A (cVec1 i) := by
  refine ⟨Q5_cVec i cIdx |>.trans_lt (by norm_num), ?_⟩
  change B5 i (cVec i cIdx) (cVec1 i) < 0
  rw [B5_xy']; fin_cases i <;> fin_cases cIdx <;>
    simp [cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2] <;> norm_num


/-- Summand of the `β`-sum `Σ^{(c)}`. -/
private noncomputable def betaTerm (i : Fin 2) (c a b : Fin 2 → ℝ) (τ : ℂ) (n : Fin 2 → ℤ) : ℂ :=
  let ν : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ)
  ((Real.sign (B5 i c ν) * betaFn (-(B5 i c ν ^ 2 / Q5 i c) * τ.im) : ℝ) : ℂ) *
    cexp (2 * π * I * (Q5 i ν : ℂ) * τ + 2 * π * I * (B5 i ν b : ℂ))

private lemma norm_sq_le_two (ν : Fin 2 → ℝ) : ‖ν‖ ^ 2 ≤ ν 0 ^ 2 + ν 1 ^ 2 := by
  have h : ‖ν‖ ≤ Real.sqrt (ν 0 ^ 2 + ν 1 ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    fin_cases k
    · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg (ν 1)])
    · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg (ν 0)])
  calc ‖ν‖ ^ 2 ≤ Real.sqrt (ν 0 ^ 2 + ν 1 ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

private lemma Qc_coercive5 (i cIdx : Fin 2) (ν : Fin 2 → ℝ) :
    (1 / 10) * ‖ν‖ ^ 2 ≤ MockTheta.IndefiniteTheta.quadFormQc (matOf i) (cVec i cIdx) ν := by
  have h := norm_sq_le_two ν
  have e : MockTheta.IndefiniteTheta.quadFormQc (matOf i) (cVec i cIdx) ν =
      Q5 i ν - B5 i (cVec i cIdx) ν ^ 2 / (2 * Q5 i (cVec i cIdx)) := rfl
  rw [e, Q5_cVec, Q5_x', B5_xy']
  fin_cases i <;> fin_cases cIdx <;>
    simp [cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2] <;>
    nlinarith [sq_nonneg (ν 0 - ν 1), sq_nonneg (ν 0 + ν 1), sq_nonneg (ν 0), sq_nonneg (ν 1),
      sq_nonneg (3 * ν 0 - 2 * ν 1), sq_nonneg (3 * ν 0 + 2 * ν 1),
      sq_nonneg (4 * ν 0 - 3 * ν 1), sq_nonneg (4 * ν 0 + 3 * ν 1)]

private lemma summable_betaTerm (i cIdx : Fin 2) (a b : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (betaTerm i (cVec i cIdx) a b τ) := by
  set c := cVec i cIdx
  have hc₀ : (A5form i).Q (cVec1 i) < 0 := by
    have := Q5_cVec i 0; change Q5 i (cVec1 i) < 0; rw [show cVec1 i = cVec i 0 from rfl, this]
    norm_num
  have hb := (MockTheta.IndefiniteTheta.indefWeight_bound (A5form i) hc₀ (cVec_mem i cIdx)
    (cVec_mem i cIdx)).1 c (Set.mem_insert _ _)
  set s : ℝ := 2 * π * τ.im * (1 / 10) with hs
  have hs0 : 0 < s := by positivity
  have hsum : Summable (fun n : (Set.univ : Set (Fin 2 → ℤ)) ↦
      Real.exp (-(s * ‖a + fun k ↦ ((n : Fin 2 → ℤ) k : ℝ)‖ ^ 2))) := by
    have h := (MockTheta.IndefiniteTheta.lattice_sum_exp_linear a Set.univ (fun v ↦ s * ‖v‖ ^ 2) (m := 1)
      (C := 1 / (4 * s)) one_pos (by positivity) fun n _ ↦ by
        have : 0 ≤ s * (‖a + fun k ↦ (n k : ℝ)‖ - 1 / (2 * s)) ^ 2 := by positivity
        have e : s * (‖a + fun k ↦ (n k : ℝ)‖ - 1 / (2 * s)) ^ 2 =
            s * ‖a + fun k ↦ (n k : ℝ)‖ ^ 2 - ‖a + fun k ↦ (n k : ℝ)‖ + 1 / (4 * s) := by
          field_simp; ring
        linarith).2.1
    exact h
  have hsum' : Summable (fun n : Fin 2 → ℤ ↦
      Real.exp (-(s * ‖a + fun k ↦ (n k : ℝ)‖ ^ 2))) :=
    (Equiv.Set.univ (Fin 2 → ℤ)).summable_iff.mp hsum
  refine Summable.of_norm_bounded hsum' fun n => ?_
  set ν : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ)
  have h1 := hb ν τ hτ
  have h2 := Qc_coercive5 i cIdx ν
  unfold betaTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (2 * π * I * (Q5 i ν : ℂ) * τ + 2 * π * I * (B5 i ν b : ℂ)).re =
      -2 * π * (A5form i).Q ν * τ.im := by
    simp [Complex.mul_re, A5form_Q]
  rw [hre]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  change -2 * π * MockTheta.IndefiniteTheta.quadFormQc (matOf i) c ν * τ.im ≤ -(s * ‖ν‖ ^ 2)
  rw [hs]
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * π * τ.im)]


private lemma B5_symm' (i : Fin 2) (x y : Fin 2 → ℝ) : B5 i x y = B5 i y x := by
  rw [B5_xy', B5_xy']; ring

private lemma vth5_decomp (i : Fin 2) (a b : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i a b τ = ThetaSgn i a b τ - ∑' n, betaTerm i (cVec i 0) a b τ n +
      ∑' n, betaTerm i (cVec i 1) a b τ n := by
  have hsqrtτ : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr hτ
  have hsgn_pos : ∀ (x a : ℝ), 0 < a → Real.sign (x * a) = Real.sign x := fun x a ha ↦ by
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h ha), Real.sign_of_neg h]
    · rw [h, zero_mul, Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos h ha), Real.sign_of_pos h]
  have hsingle : ∀ (cIdx : Fin 2) (ν : Fin 2 → ℝ),
      MockTheta.IndefiniteTheta.indefWeightSingle (matOf i) (cVec i cIdx) ν τ =
        ((Real.sign (B5 i (cVec i cIdx) ν) *
          (1 - betaFn (-(B5 i (cVec i cIdx) ν ^ 2 / Q5 i (cVec i cIdx)) * τ.im)) : ℝ) : ℂ) := by
    intro cIdx ν
    have hq : quadForm (matOf i) (cVec i cIdx) < 0 := by
      change Q5 i (cVec i cIdx) < 0; rw [Q5_cVec]; norm_num
    unfold MockTheta.IndefiniteTheta.indefWeightSingle
    simp only [hq, ↓reduceIte]
    rw [LerchSums.errE_eq_sgn_beta]
    change ((Real.sign (B5 i (cVec i cIdx) ν / Real.sqrt (-Q5 i (cVec i cIdx)) * Real.sqrt τ.im) *
      (1 - betaFn ((B5 i (cVec i cIdx) ν / Real.sqrt (-Q5 i (cVec i cIdx)) *
        Real.sqrt τ.im) ^ 2)) : ℝ) : ℂ) = _
    rw [Q5_cVec]
    have h15 : (0 : ℝ) < Real.sqrt (-(-15)) := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_mul_inv, mul_assoc, hsgn_pos _ _ (by positivity), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hτ.le]
    congr 4
    ring
  have hterm : ∀ n : Fin 2 → ℤ,
      MockTheta.IndefiniteTheta.indefThetaTerm (matOf i) (cVec1 i) (cVec2 i) a b τ n =
        ThetaSgnTerm i a b n τ - betaTerm i (cVec i 0) a b τ n + betaTerm i (cVec i 1) a b τ n := by
    intro n
    unfold MockTheta.IndefiniteTheta.indefThetaTerm MockTheta.IndefiniteTheta.indefWeight ThetaSgnTerm betaTerm
    rw [show cVec1 i = cVec i 0 from rfl, show cVec2 i = cVec i 1 from rfl, hsingle, hsingle]
    dsimp only
    rw [B5_symm' i _ (cVec i 0), B5_symm' i _ (cVec i 1)]
    simp only [show ∀ x, quadForm (matOf i) x = Q5 i x from fun _ => rfl,
      show ∀ x y, bilinForm (matOf i) x y = B5 i x y from fun _ _ => rfl]
    push_cast; ring
  have h1 : Summable (fun n ↦ ThetaSgnTerm i a b n τ) :=
    ((ThetaSgn_summable i a b).1 τ hτ).of_norm
  have h2 := summable_betaTerm i 0 a b hτ
  have h3 := summable_betaTerm i 1 a b hτ
  unfold vth5
  rw [MockTheta.IndefiniteTheta.indefTheta_eq_tsum]
  simp_rw [hterm]
  rw [(h1.sub h2).tsum_add h3, h1.tsum_sub h2]
  rfl


private def cZ5 : Fin 2 → Fin 2 → Fin 2 → ℤ
  | 0, 0 => ![2, 5]
  | 0, 1 => ![-2, 5]
  | 1, 0 => ![3, 5]
  | 1, 1 => ![-3, 5]

private lemma cZ5_cast (i cIdx : Fin 2) : (fun k ↦ ((cZ5 i cIdx k : ℤ) : ℝ)) = cVec i cIdx := by
  funext k
  fin_cases i <;> fin_cases cIdx <;> fin_cases k <;>
    simp [cZ5, cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2]

private lemma cZ5_prim (i cIdx : Fin 2) : MockTheta.IndefiniteTheta.IsPrimitive (cZ5 i cIdx) := by
  fin_cases i <;> fin_cases cIdx <;> (unfold MockTheta.IndefiniteTheta.IsPrimitive; rfl)

private lemma betaSum_eq (i cIdx : Fin 2) (j : Fin 6) {τ : ℂ} (hτ : 0 < τ.im)
    (P : Finset (Fin 2 → ℝ))
    (hP : IsStripReps (fun μ ↦ B5 i (cVec i cIdx) μ / (2 * Q5 i (cVec i cIdx)))
      (fun ξ ↦ B5 i (cVec i cIdx) (fun k ↦ (ξ k : ℝ)) = 0) (dataA i j) P) :
    ∑' n, betaTerm i (cVec i cIdx) (dataA i j) (dataB i j) τ n =
      -∑ μ₀ ∈ P, Rab (B5 i (cVec i cIdx) μ₀ / (2 * Q5 i (cVec i cIdx)))
        (-B5 i (cVec i cIdx) (dataB i j)) (30 * τ) * innerXi i (cVec i cIdx) μ₀ (dataB i j) τ := by
  have hc := cZ5_cast i cIdx
  have h := MockTheta.SeventhOrder.betaSum_reduce (A5form i) (cVec1 i) (cZ5 i cIdx) (cZ5_prim i cIdx)
    (by rw [hc]; exact cVec_mem i cIdx) (dataA i j) (dataB i j) P
    (by rw [hc]; exact hP.1) (by rw [hc]; exact hP.2) hτ
  simp only [] at h
  rw [hc] at h
  simp only [A5form_B, A5form_Q] at h
  refine h.trans ?_
  rw [show (-2 * (Q5 i (cVec i cIdx) : ℂ) * τ) = 30 * τ by rw [Q5_cVec]; push_cast; ring]
  rfl


private lemma F51_mTheta {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) :
    F51 τ j = multPref 0 j τ * ThetaSgn 0 (dataA 0 j) (dataB 0 j) τ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := lemma48 hτ
  have he : LerchSums.eta τ ≠ 0 := LerchSums.eta_ne_zero τ hτ
  have hz : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz' : zeta 8 * zeta 8 ^ (-1 : ℤ) = 1 := by
    rw [zpow_neg_one, mul_inv_cancel₀ hz]
  fin_cases j
  · show _ = _ * ThetaSgn 0 ![1 / 10, 0] ![0, 1 / 4] τ
    rw [← h0]; simp only [F51, multPref]; field_simp; simp
  · show _ = _ * ThetaSgn 0 ![3 / 10, 0] ![0, 1 / 4] τ
    rw [← h1]; simp only [F51, multPref]; field_simp; simp
  · show _ = _ * ThetaSgn 0 ![1 / 5, 1 / 4] ![1 / 2, 1] τ
    rw [← h2]; simp only [F51, multPref]; field_simp; simp
  · show _ = _ * ThetaSgn 0 ![2 / 5, 1 / 4] ![1 / 2, 2] τ
    rw [← h3]; simp only [F51, multPref]; field_simp; simp
  · show _ = _ * ThetaSgn 0 ![1 / 5, 1 / 4] ![0, 1 / 4] τ
    rw [← h4]; simp only [F51, multPref]; field_simp
    simp
  · show _ = _ * ThetaSgn 0 ![2 / 5, 1 / 4] ![0, 1 / 4] τ
    rw [← h5]; simp only [F51, multPref]; field_simp
    simp


private lemma F52_mTheta {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) :
    F52 τ j = multPref 1 j τ * ThetaSgn 1 (dataA 1 j) (dataB 1 j) τ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := lemma411 hτ
  have he : LerchSums.eta τ ≠ 0 := LerchSums.eta_ne_zero τ hτ
  have he2 : LerchSums.eta (2 * τ) ≠ 0 := LerchSums.eta_ne_zero _ (by simp; linarith)
  have he3 : LerchSums.eta (τ / 2) ≠ 0 := LerchSums.eta_ne_zero _ (by simp; linarith)
  have he4 : LerchSums.eta ((τ + 1) / 2) ≠ 0 := LerchSums.eta_ne_zero _ (by simp; linarith)
  have hz : ∀ n : ℕ, zeta n ≠ 0 := fun n => Complex.exp_ne_zero _
  have hzz : ∀ (n : ℕ) (k : ℤ), zeta n ^ k * zeta n ^ (-k) = 1 := fun n k => by
    rw [← zpow_add₀ (hz n), add_neg_cancel, zpow_zero]
  have hz1 : ∀ n : ℕ, zeta n * zeta n ^ (-1 : ℤ) = 1 := fun n => by
    simpa using hzz n 1
  fin_cases j
  · show F52 τ 0 = multPref 1 0 τ * ThetaSgn 1 ![1 / 10, 1 / 6] ![0, 1 / 6] τ
    rw [← h0, show F52 τ 0 = 2 * cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * MockTheta.SeventeenFunctions.Fifth.psi0 (cexp (2 * π * I * τ)) from rfl, show multPref 1 0 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
    simp only [zpow_neg, zpow_ofNat]
    have := hz 12; have := hz 60; have := hz 16
    field_simp
  · show F52 τ 1 = multPref 1 1 τ * ThetaSgn 1 ![3 / 10, 1 / 6] ![0, 1 / 6] τ
    rw [← h1, show F52 τ 1 = 2 * cexp (2 * π * I * (11 / 60 : ℂ) * τ) * MockTheta.SeventeenFunctions.Fifth.psi1 (cexp (2 * π * I * τ)) from rfl, show multPref 1 1 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
    simp only [zpow_neg, zpow_ofNat]
    have := hz 12; have := hz 60; have := hz 16
    field_simp
  · show F52 τ 2 = multPref 1 2 τ * ThetaSgn 1 ![1 / 5, 1 / 6] ![1 / 10, 1 / 6] τ
    rw [← h2, show F52 τ 2 = cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * MockTheta.SeventeenFunctions.Fifth.phi0 (-cexp (π * I * τ)) from rfl, show multPref 1 2 τ = zeta 60 ^ (-1 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
    simp only [zpow_neg, zpow_ofNat]
    have := hz 12; have := hz 60; have := hz 16
    field_simp
  · show F52 τ 3 = multPref 1 3 τ * ThetaSgn 1 ![2 / 5, 1 / 6] ![1 / 10, 1 / 6] τ
    rw [← h3, show F52 τ 3 = -cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * MockTheta.SeventeenFunctions.Fifth.phi1 (-cexp (π * I * τ)) from rfl, show multPref 1 3 τ = zeta 60 ^ (-7 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
    simp only [zpow_neg, zpow_ofNat]
    have := hz 12; have := hz 60; have := hz 16
    field_simp
  · show F52 τ 4 = multPref 1 4 τ * ThetaSgn 1 ![1 / 5, 1 / 6] ![0, 1 / 6] τ
    rw [← h4, show F52 τ 4 = cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * MockTheta.SeventeenFunctions.Fifth.phi0 (cexp (π * I * τ)) from rfl, show multPref 1 4 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
    simp only [zpow_neg, zpow_ofNat]
    have := hz 12; have := hz 60; have := hz 16
    field_simp
  · show F52 τ 5 = multPref 1 5 τ * ThetaSgn 1 ![2 / 5, 1 / 6] ![0, 1 / 6] τ
    rw [← h5, show F52 τ 5 = cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * MockTheta.SeventeenFunctions.Fifth.phi1 (cexp (π * I * τ)) from rfl, show multPref 1 5 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
    simp only [zpow_neg, zpow_ofNat]
    have := hz 12; have := hz 60; have := hz 16
    field_simp


private lemma completion_alg (m Θ S1 S2 : ℂ) :
    m * Θ = m * (Θ - -S1 + -S2) + m * (-S1 + S2) := by ring

/-! ### Row 6.6.12: The completion identities (`p5:thm:completion`) -/

/-- **Theorem 6.6.12 (first identity)** (`p5:thm:completion`).
For `τ ∈ ℍ`, `F_{5, 1}(τ) = H_{5, 1}(τ) + G_{5, 1}(τ)`. -/
theorem F51_eq {τ : ℂ} (hτ : 0 < τ.im) :
    F51 τ = H51 τ + G51 τ := by
  funext j
  obtain ⟨-, -, P₁, h1a, h1b, -, -⟩ := kappa_table 0 j 0
  obtain ⟨-, -, P₂, h2a, h2b, -, -⟩ := kappa_table 0 j 1
  have hG := (phase_ledger hτ).2.2 0 j P₁ P₂ h1a h1b h2a h2b
  rw [if_pos rfl, show cVec1 0 = cVec 0 0 from rfl, show cVec2 0 = cVec 0 1 from rfl] at hG
  have e1 := betaSum_eq 0 0 j hτ P₁ ⟨h1a, h1b⟩
  have e2 := betaSum_eq 0 1 j hτ P₂ ⟨h2a, h2b⟩
  rw [Pi.add_apply, F51_mTheta hτ j, ← hG,
    show H51 τ j = multPref 0 j τ * vth5 0 (dataA 0 j) (dataB 0 j) τ from rfl,
    vth5_decomp 0 _ _ hτ, e1, e2]
  exact completion_alg _ _ _ _

/-- **Theorem 6.6.12 (second identity)** (`p5:thm:completion`).
For `τ ∈ ℍ`, `F_{5, 2}(τ) = H_{5, 2}(τ) + G_{5, 2}(τ)`. -/
theorem F52_eq {τ : ℂ} (hτ : 0 < τ.im) :
    F52 τ = H52 τ + G52 τ := by
  funext j
  obtain ⟨-, -, P₁, h1a, h1b, -, -⟩ := kappa_table 1 j 0
  obtain ⟨-, -, P₂, h2a, h2b, -, -⟩ := kappa_table 1 j 1
  have hG := (phase_ledger hτ).2.2 1 j P₁ P₂ h1a h1b h2a h2b
  rw [if_neg (by decide), show cVec1 1 = cVec 1 0 from rfl, show cVec2 1 = cVec 1 1 from rfl] at hG
  have e1 := betaSum_eq 1 0 j hτ P₁ ⟨h1a, h1b⟩
  have e2 := betaSum_eq 1 1 j hτ P₂ ⟨h2a, h2b⟩
  rw [Pi.add_apply, F52_mTheta hτ j, ← hG,
    show H52 τ j = multPref 1 j τ * vth5 1 (dataA 1 j) (dataB 1 j) τ from rfl,
    vth5_decomp 1 _ _ hτ, e1, e2]
  exact completion_alg _ _ _ _

end Fifth

end MockTheta.FifthOrder
