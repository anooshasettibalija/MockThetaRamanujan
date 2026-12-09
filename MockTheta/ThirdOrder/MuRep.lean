import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Defs
import MockTheta.ThirdOrder.Mu
import MockTheta.ThirdOrder.Appell
import MockTheta.SeventeenFunctions.Defs

/-!
# All seven third order functions via Zwegers' `μ`

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.9 All seven functions via the Lerch sum.

The `μ`-representations of all seven third order functions in derived form (Table `p2:tab:dict2`):
`(Q;Q)_∞ g₃(ζ; Q) = Θ_F + e^{-3πiα_F} ϑ(σ_F; 3σ_F) B_F`, with the theta quotients `Θ_F` identified as
eta-quotients and the bracket `B_F` collapsed to a single `μ` for `f, χ, ω, ρ`; and the seven
`g₃`-forms (`f = 2 - 2g₃(-1; q)`, …, `ρ = g₃(ζ₃q; q²)`).

## Main declarations
* `MockTheta.ThirdOrder.muDictAlpha`, `MockTheta.ThirdOrder.muDictSigma`, `MockTheta.ThirdOrder.muDictTheta`,
  `MockTheta.ThirdOrder.muDictB` — the entries of the dictionary table.
* `MockTheta.ThirdOrder.thirdOrder_mu_representations_derived` — Theorem `p2:thm:murep-derived`.
* `MockTheta.ThirdOrder.thirdOrder_g3_forms` — Theorem `p2:thm:murep`, the seven `g₃`-forms.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.9.1`, `3.9.2`.

The TeX's remark that `B_φ, B_ψ, B_ν` do not collapse is a remark about the method and is not
formalised.
-/

namespace MockTheta.ThirdOrder

open Complex Real
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)
open MockTheta.LerchSums (lerchMu jacobiTheta)

/-! ### Helpers for rows 3.9.1 and 3.9.2 -/

section MuRepHelpers

private lemma g3Fn_eq_g3 (x q : ℂ) : MockTheta.SeventeenFunctions.g3Fn x q = g3 x q := by
  simp only [MockTheta.SeventeenFunctions.g3Fn, g3, g3Term, one_div]

private lemma ne_zpow_of_norm_one {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : ‖x‖ = 1)
    (hx1 : x ≠ 1) (m : ℤ) : x ≠ q ^ m := by
  intro h
  have hn : ‖q‖ ^ m = 1 := by rw [← norm_zpow, ← h, hx]
  rw [zpow_eq_one_iff_right₀ hq0.le hq1.ne] at hn
  subst hn
  exact hx1 (by simpa using h)

/-- `‖q‖^a = ‖q‖^b` forces `a = b` for `0 < ‖q‖ < 1`. -/
private lemma zpow_norm_inj {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {a b : ℤ}
    (h : ‖q‖ ^ a = ‖q‖ ^ b) : a = b :=
  zpow_right_injective₀ hq0 hq1.ne h

private lemma poch_ne_zero_of_norm {x Q : ℂ} (hx : ‖x‖ < 1) (hQ : ‖Q‖ ≤ 1) (n : ℕ) :
    qPochhammer x Q n ≠ 0 :=
  MockTheta.BaileyChain.qPochhammer_ne_zero fun k _ h ↦ by
    have : ‖x * Q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖x‖ * ‖Q‖ ^ k ≤ ‖x‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hx
    rw [h, norm_one] at this
    exact lt_irrefl _ this

private lemma zeta3_prim : IsPrimitiveRoot (zeta 3) 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma zeta3_sq : zeta 3 ^ 2 + zeta 3 + 1 = 0 := by
  have h := zeta3_prim.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  linear_combination h

private lemma zeta3_ne_zero : zeta 3 ≠ 0 := Complex.exp_ne_zero _

private lemma norm_zeta3 : ‖zeta 3‖ = 1 := zeta3_prim.norm'_eq_one (by norm_num)

private lemma zeta3_inv : (zeta 3)⁻¹ = -1 - zeta 3 := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ zeta3_ne_zero]
  linear_combination -zeta3_sq

/-- `(q; q⁴)_m (q³; q⁴)_m = (q; q²)_{2m}`. -/
private lemma poch_q4_split (q : ℂ) (m : ℕ) :
    qPochhammer q (q ^ 4) m * qPochhammer (q ^ 3) (q ^ 4) m = qPochhammer q (q ^ 2) (2 * m) := by
  induction m with
  | zero => simp [MockTheta.BaileyChain.qPochhammer]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [MockTheta.BaileyChain.qPochhammer, Finset.prod_range_succ] at ih ⊢
    rw [← ih]
    ring

private lemma pochInf_mul_neg {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p * qPochhammerInf (-a) p = qPochhammerInf (a ^ 2) (p ^ 2) := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hfin : ∀ N : ℕ, qPochhammer a p N * qPochhammer (-a) p N = qPochhammer (a ^ 2) (p ^ 2) N := by
    intro N
    induction N with
    | zero => simp [qPochhammer]
    | succ N ih =>
      rw [MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
        MockTheta.BaileyChain.qPochhammer_succ_right, ← ih, ← pow_mul, mul_comm 2 N, pow_mul]; ring
  have hL := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (-a) hp)
  have hR := MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (a ^ 2) hp2
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

private lemma pochInf_even_odd {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p = qPochhammerInf a (p ^ 2) * qPochhammerInf (p * a) (p ^ 2) := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hfin : ∀ N : ℕ,
      qPochhammer a p (2 * N) = qPochhammer a (p ^ 2) N * qPochhammer (p * a) (p ^ 2) N := by
    intro N
    induction N with
    | zero => simp [qPochhammer]
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right, ih,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right]
      have h1 : a * (p ^ 2) ^ N = a * p ^ (2 * N) := by rw [← pow_mul]
      have h2 : p * a * (p ^ 2) ^ N = a * p ^ (2 * N + 1) := by
        rw [← pow_mul, pow_succ']; ring
      rw [h1, h2]; ring
  have hL : Filter.Tendsto (fun N : ℕ ↦ qPochhammer a p (2 * N))
      Filter.atTop (nhds (qPochhammerInf a p)) :=
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hR := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp2).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (p * a) hp2)
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

private lemma pochInf_ne_zero_of_norm {x Q : ℂ} (hQ : ‖Q‖ < 1) (hx : ‖x‖ < 1) :
    qPochhammerInf x Q ≠ 0 :=
  MockTheta.BaileyChain.qPochhammerInf_ne_zero hQ fun k h ↦ by
    have : ‖x * Q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖x‖ * ‖Q‖ ^ k ≤ ‖x‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hQ.le
        _ < 1 := by rw [mul_one]; exact hx
    rw [h, norm_one] at this; exact lt_irrefl _ this

private lemma eta_eq_poch (τ : ℂ) :
    LerchSums.eta τ = cexp (2 * π * I * τ / 24) *
      qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) := by
  unfold LerchSums.eta qPochhammerInf
  congr 1
  exact tprod_congr fun n ↦ by rw [pow_succ']

private lemma real_exp_zpow (x : ℝ) (n : ℤ) : Real.exp x ^ n = Real.exp (n * x) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, ← Real.exp_nat_mul]; push_cast; ring_nf
  · rw [zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf

/-- `w ∉ R^ℤ` from the imaginary parts (and `w ≠ 1` in the only possible case `n = 0`). -/
private lemma hw_of_im {α σ : ℂ}
    (h : ∀ n : ℤ, α.im = n * σ.im → n = 0 ∧ cexp (2 * π * I * α) ^ 3 ≠ 1) :
    ∀ n : ℤ, cexp (2 * π * I * α) ^ 3 ≠ (cexp (2 * π * I * σ) ^ 3) ^ n := by
  intro n heq
  have hn := congrArg norm heq
  rw [norm_zpow, norm_pow, norm_pow, Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, real_exp_zpow, Real.exp_eq_exp] at hn
  have hre : ∀ z : ℂ, (2 * π * I * z).re = -(2 * π * z.im) := fun z ↦ by simp [Complex.mul_re]
  rw [hre, hre] at hn
  have him : α.im = n * σ.im := by
    have := Real.pi_pos
    have h6 : (6 * π) * α.im = (6 * π) * (n * σ.im) := by push_cast at hn; linarith
    exact mul_left_cancel₀ (by positivity) h6
  obtain ⟨rfl, hne⟩ := h n him
  exact hne (by simpa using heq)

private lemma cexp_cube_ne_one {α : ℂ} {r : ℝ} (hα : 3 * α = r) (hr : ∀ m : ℤ, r ≠ m) :
    cexp (2 * π * I * α) ^ 3 ≠ 1 := by
  rw [← Complex.exp_nat_mul]
  intro h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
  apply hr m
  have h : (r : ℂ) * (2 * π * I) = m * (2 * π * I) := by rw [← hα, ← hm]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h

private lemma im_ratio {t : ℝ} (ht : 0 < t) {n : ℤ} {a b : ℕ} (h : (a : ℝ) * t = n * (b * t)) :
    (a : ℤ) = n * b := by
  have : (a : ℝ) = n * b := mul_right_cancel₀ ht.ne' (by linarith)
  exact_mod_cast this

end MuRepHelpers

/-! ### Row 3.9.1: `μ`-representations, derived form (`p2:thm:murep-derived`) -/

/-- The parameter `α_F` of Table `p2:tab:dict2` (as a function of `τ`, `√q = e^{πiτ}`). -/
noncomputable def muDictAlpha : ThirdOrderName → ℂ → ℂ
  | .f, _ => 1 / 2
  | .phi, _ => 1 / 4
  | .psi, τ => τ
  | .chi, _ => 5 / 6
  | .omega, τ => τ
  | .nu, τ => 1 / 4 + τ / 2
  | .rho, τ => 1 / 3 + τ

/-- The parameter `σ_F` of Table `p2:tab:dict2` (as a function of `τ`). -/
noncomputable def muDictSigma : ThirdOrderName → ℂ → ℂ
  | .f, τ => τ
  | .phi, τ => τ
  | .psi, τ => 4 * τ
  | .chi, τ => τ
  | .omega, τ => 2 * τ
  | .nu, τ => τ
  | .rho, τ => 2 * τ

/-- The theta quotient `Θ_F = (R;R)_∞² / ((w;R)_∞ (R/w;R)_∞)` with `R = Q³ = e^{6πiσ_F}`,
`w = ζ³ = e^{6πiα_F}` (`p2:thm:murep-derived`). -/
noncomputable def muDictTheta (F : ThirdOrderName) (τ : ℂ) : ℂ :=
  let R := cexp (2 * π * I * muDictSigma F τ) ^ 3
  let w := cexp (2 * π * I * muDictAlpha F τ) ^ 3
  qPochhammerInf R R ^ 2 / (qPochhammerInf w R * qPochhammerInf (R / w) R)

/-- The bracket `B_F = ζ μ(3α_F, σ_F; 3σ_F) + ζ² e^{-πiσ_F} μ(3σ_F - 3α_F, σ_F; 3σ_F)`
(`p2:thm:murep-derived`). -/
noncomputable def muDictB (F : ThirdOrderName) (τ : ℂ) : ℂ :=
  let α := muDictAlpha F τ
  let σ := muDictSigma F τ
  cexp (2 * π * I * α) * lerchMu (3 * α) σ (3 * σ) +
    cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * lerchMu (3 * σ - 3 * α) σ (3 * σ)

/-- **Theorem 3.9.1** (`p2:thm:murep-derived`). Let `τ ∈ ℍ`, `q^x = e^{2πiτx}`. For each row
`F` of Table `p2:tab:dict2`, with `Q = e^{2πiσ_F}`, `ζ = e^{2πiα_F}`, `R = Q³`, `w = ζ³`:
`w ∉ R^ℤ` and `(Q;Q)_∞ g₃(ζ; Q) = Θ_F + e^{-3πiα_F} ϑ(σ_F; 3σ_F) B_F`. Moreover
(1) the theta quotients are the eta-quotients
`Θ_f = Θ_χ = η(3τ)⁴/(2η(6τ)²)`, `Θ_φ = η(3τ)²η(6τ)/((1+i)η(12τ))`,
`Θ_ψ = q^{-9/8} η(12τ)²η(6τ)/η(3τ)`, `Θ_ω = Θ_ρ = q^{-3/4} η(6τ)⁴/η(3τ)²`,
`Θ_ν = q^{-3/8} η(3τ)³η(12τ)/η(6τ)²`;
(2) in the collapsed cases (`q^{1/8} = e^{πiτ/4}`)
`B_f = 2μ(½, τ; 3τ) + q^{1/8}`, `B_χ = μ(½, τ; 3τ) + e^{πi/3} q^{1/8}`,
`B_ω = 2q μ(3τ, 2τ; 6τ)`, `B_ρ = q μ(3τ, 2τ; 6τ)`.
(The statement that `B_φ, B_ψ, B_ν` do not collapse is a remark about the method and is not
formalized.) -/
theorem thirdOrder_mu_representations_derived {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ F : ThirdOrderName,
      (∀ n : ℤ, cexp (2 * π * I * muDictAlpha F τ) ^ 3 ≠
        (cexp (2 * π * I * muDictSigma F τ) ^ 3) ^ n) ∧
      qPochhammerInf (cexp (2 * π * I * muDictSigma F τ)) (cexp (2 * π * I * muDictSigma F τ)) *
          g3 (cexp (2 * π * I * muDictAlpha F τ)) (cexp (2 * π * I * muDictSigma F τ)) =
        muDictTheta F τ +
          cexp (-3 * π * I * muDictAlpha F τ) *
            jacobiTheta (muDictSigma F τ) (3 * muDictSigma F τ) * muDictB F τ) ∧
    (muDictTheta .f τ = LerchSums.eta (3 * τ) ^ 4 / (2 * LerchSums.eta (6 * τ) ^ 2) ∧
      muDictTheta .chi τ = LerchSums.eta (3 * τ) ^ 4 / (2 * LerchSums.eta (6 * τ) ^ 2) ∧
      muDictTheta .phi τ = LerchSums.eta (3 * τ) ^ 2 * LerchSums.eta (6 * τ) / ((1 + I) * LerchSums.eta (12 * τ)) ∧
      muDictTheta .psi τ =
        cexp (2 * π * I * τ * (-9 / 8)) * (LerchSums.eta (12 * τ) ^ 2 * LerchSums.eta (6 * τ) / LerchSums.eta (3 * τ)) ∧
      muDictTheta .omega τ =
        cexp (2 * π * I * τ * (-3 / 4)) * (LerchSums.eta (6 * τ) ^ 4 / LerchSums.eta (3 * τ) ^ 2) ∧
      muDictTheta .rho τ =
        cexp (2 * π * I * τ * (-3 / 4)) * (LerchSums.eta (6 * τ) ^ 4 / LerchSums.eta (3 * τ) ^ 2) ∧
      muDictTheta .nu τ =
        cexp (2 * π * I * τ * (-3 / 8)) * (LerchSums.eta (3 * τ) ^ 3 * LerchSums.eta (12 * τ) / LerchSums.eta (6 * τ) ^ 2)) ∧
    (muDictB .f τ = 2 * lerchMu (1 / 2) τ (3 * τ) + cexp (π * I * τ / 4) ∧
      muDictB .chi τ = lerchMu (1 / 2) τ (3 * τ) + cexp (π * I / 3) * cexp (π * I * τ / 4) ∧
      muDictB .omega τ = 2 * cexp (2 * π * I * τ) * lerchMu (3 * τ) (2 * τ) (6 * τ) ∧
      muDictB .rho τ = cexp (2 * π * I * τ) * lerchMu (3 * τ) (2 * τ) (6 * τ)) := by
  set q : ℂ := cexp (2 * π * I * τ) with hqdef
  have hqne : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := by
    rw [hqdef, Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_lt_exp.2
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.pi_pos]
  clear_value q
  have hpow : ∀ k : ℕ, 0 < k → ‖q ^ k‖ < 1 := fun k hk ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 hk.ne'
  have hσ : ∀ F : ThirdOrderName, 0 < (muDictSigma F τ).im := by
    intro F; cases F <;> simp [muDictSigma] <;> linarith
  have hw : ∀ F : ThirdOrderName, ∀ n : ℤ, cexp (2 * π * I * muDictAlpha F τ) ^ 3 ≠
      (cexp (2 * π * I * muDictSigma F τ) ^ 3) ^ n := by
    intro F
    apply hw_of_im
    intro n hn
    have hz : (n : ℝ) * τ.im = 0 → n = 0 := fun h ↦ by
      rcases mul_eq_zero.1 h with h | h
      · exact_mod_cast h
      · exact absurd h hτ.ne'
    cases F <;> simp only [muDictAlpha, muDictSigma] at hn ⊢
    · refine ⟨hz (by simpa using hn.symm), cexp_cube_ne_one (r := 3 / 2) (by push_cast; ring)
        fun m h ↦ ?_⟩
      have : (3 : ℝ) = 2 * m := by linarith
      have : (3 : ℤ) = 2 * m := by exact_mod_cast this
      omega
    · refine ⟨hz (by simpa using hn.symm), cexp_cube_ne_one (r := 3 / 4) (by push_cast; ring)
        fun m h ↦ ?_⟩
      have : (3 : ℝ) = 4 * m := by linarith
      have : (3 : ℤ) = 4 * m := by exact_mod_cast this
      omega
    · exfalso
      have := im_ratio hτ (a := 1) (b := 4) (n := n) (by simp at hn; push_cast; linarith)
      omega
    · refine ⟨hz (by simpa using hn.symm), cexp_cube_ne_one (r := 5 / 2) (by push_cast; ring)
        fun m h ↦ ?_⟩
      have : (5 : ℝ) = 2 * m := by linarith
      have : (5 : ℤ) = 2 * m := by exact_mod_cast this
      omega
    · exfalso
      have := im_ratio hτ (a := 1) (b := 2) (n := n) (by simp at hn; push_cast; linarith)
      omega
    · exfalso
      have := im_ratio hτ (a := 1) (b := 2) (n := n) (by simp at hn; push_cast; linarith)
      omega
    · exfalso
      have := im_ratio hτ (a := 1) (b := 2) (n := n) (by simp at hn; push_cast; linarith)
      omega
  refine ⟨fun F ↦ ⟨hw F, ?_⟩, ?_, ?_⟩
  · rw [g3_eq_mu (hσ F) (hw F)]; rfl
  · set t : ℂ := cexp (2 * π * I * τ / 24) with htdef
    have htne : t ≠ 0 := Complex.exp_ne_zero _
    clear_value t
    have heta : ∀ k : ℕ, LerchSums.eta ((k : ℂ) * τ) = t ^ k * qPochhammerInf (q ^ k) (q ^ k) := by
      intro k
      rw [eta_eq_poch, show 2 * π * I * ((k : ℂ) * τ) / 24 = k * (2 * π * I * τ / 24) by ring,
        show 2 * π * I * ((k : ℂ) * τ) = k * (2 * π * I * τ) by ring, Complex.exp_nat_mul,
        Complex.exp_nat_mul, ← htdef, ← hqdef]
    have e3 : LerchSums.eta (3 * τ) = t ^ 3 * qPochhammerInf (q ^ 3) (q ^ 3) := by
      exact_mod_cast heta 3
    have e6 : LerchSums.eta (6 * τ) = t ^ 6 * qPochhammerInf (q ^ 6) (q ^ 6) := by
      exact_mod_cast heta 6
    have e12 : LerchSums.eta (12 * τ) = t ^ 12 * qPochhammerInf (q ^ 12) (q ^ 12) := by
      exact_mod_cast heta 12
    have hq2 : cexp (2 * π * I * (2 * τ)) = q ^ 2 := by
      rw [show 2 * π * I * (2 * τ) = (2 : ℕ) * (2 * π * I * τ) by push_cast; ring,
        Complex.exp_nat_mul, ← hqdef]
    have hq4 : cexp (2 * π * I * (4 * τ)) = q ^ 4 := by
      rw [show 2 * π * I * (4 * τ) = (4 : ℕ) * (2 * π * I * τ) by push_cast; ring,
        Complex.exp_nat_mul, ← hqdef]
    have htinv : ∀ (k : ℕ) (c : ℂ), c = -(k : ℂ) / 24 → cexp (2 * π * I * τ * c) = (t ^ k)⁻¹ := by
      intro k c hc
      rw [htdef, ← Complex.exp_nat_mul, ← Complex.exp_neg, hc]; congr 1; ring
    have h3 := hpow 3 (by norm_num)
    have h6 := hpow 6 (by norm_num)
    have h12 := hpow 12 (by norm_num)
    have hP3 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero h3
    have hP6 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero h6
    have hP12 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero h12
    have hM3 : qPochhammerInf (-q ^ 3) (q ^ 3) ≠ 0 :=
      pochInf_ne_zero_of_norm h3 (by rw [norm_neg]; exact h3)
    have hM6 : qPochhammerInf (-q ^ 6) (q ^ 6) ≠ 0 :=
      pochInf_ne_zero_of_norm h6 (by rw [norm_neg]; exact h6)
    have hA : qPochhammerInf (q ^ 3) (q ^ 6) ≠ 0 := pochInf_ne_zero_of_norm h6 h3
    have hmn3 : qPochhammerInf (q ^ 6) (q ^ 6) =
        qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q ^ 3) (q ^ 3) := by
      rw [pochInf_mul_neg h3, show (q ^ 3) ^ 2 = q ^ 6 by ring]
    have hmn6 : qPochhammerInf (q ^ 12) (q ^ 12) =
        qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf (-q ^ 6) (q ^ 6) := by
      rw [pochInf_mul_neg h6, show (q ^ 6) ^ 2 = q ^ 12 by ring]
    have heo3 : qPochhammerInf (q ^ 3) (q ^ 3) =
        qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (q ^ 6) (q ^ 6) := by
      rw [pochInf_even_odd (a := q ^ 3) h3, show (q ^ 3) ^ 2 = q ^ 6 by ring,
        show q ^ 3 * q ^ 3 = q ^ 6 by ring]
    have heo6 : qPochhammerInf (q ^ 3) (q ^ 6) =
        qPochhammerInf (q ^ 3) (q ^ 12) * qPochhammerInf (q ^ 9) (q ^ 12) := by
      rw [pochInf_even_odd (a := q ^ 3) h6, show (q ^ 6) ^ 2 = q ^ 12 by ring,
        show q ^ 6 * q ^ 3 = q ^ 9 by ring]
    -- f and χ share `w = -1`
    have hfchi : qPochhammerInf (q ^ 3) (q ^ 3) ^ 2 /
        (qPochhammerInf (-1) (q ^ 3) * qPochhammerInf (q ^ 3 / -1) (q ^ 3)) =
        LerchSums.eta (3 * τ) ^ 4 / (2 * LerchSums.eta (6 * τ) ^ 2) := by
      rw [MockTheta.BaileyChain.qPochhammerInf_shift (-1) h3, show -1 * q ^ 3 = -q ^ 3 by ring,
        show q ^ 3 / -1 = -q ^ 3 by ring, e3, e6, hmn3,
        show t ^ 6 = (t ^ 3) ^ 2 by ring]
      field_simp
      try ring
    -- ω and ρ share `w = q³`, `R = q⁶`
    have homrho : qPochhammerInf ((q ^ 2) ^ 3) ((q ^ 2) ^ 3) ^ 2 /
        (qPochhammerInf (q ^ 3) ((q ^ 2) ^ 3) * qPochhammerInf ((q ^ 2) ^ 3 / q ^ 3) ((q ^ 2) ^ 3)) =
        cexp (2 * π * I * τ * (-3 / 4)) * (LerchSums.eta (6 * τ) ^ 4 / LerchSums.eta (3 * τ) ^ 2) := by
      rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, show q ^ 6 / q ^ 3 = q ^ 3 by rw [div_eq_iff (pow_ne_zero _ hqne)]; ring,
        htinv 18 _ (by push_cast; ring), e3, e6, heo3]
      field_simp
      try ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- f
      simp only [muDictTheta, muDictSigma, muDictAlpha, ← hqdef]
      rw [show cexp (2 * π * I * (1 / 2)) ^ 3 = -1 by
        rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]; norm_num]
      exact hfchi
    · -- χ
      simp only [muDictTheta, muDictSigma, muDictAlpha, ← hqdef]
      rw [show cexp (2 * π * I * (5 / 6)) ^ 3 = -1 by
        rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * π * I * (5 / 6)) =
          π * I + (2 : ℕ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
          Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]; ring]
      exact hfchi
    · -- φ
      simp only [muDictTheta, muDictSigma, muDictAlpha, ← hqdef]
      rw [show cexp (2 * π * I * (1 / 4)) ^ 3 = -I by
        rw [show 2 * π * I * (1 / 4 : ℂ) = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I,
          pow_succ, I_sq]; ring]
      have hden : qPochhammerInf (-I) (q ^ 3) * qPochhammerInf (q ^ 3 / -I) (q ^ 3) =
          (1 + I) * qPochhammerInf (-q ^ 6) (q ^ 6) := by
        rw [MockTheta.BaileyChain.qPochhammerInf_shift (-I) h3, show q ^ 3 / -I = I * q ^ 3 by rw [div_neg, div_I]; ring,
          show -I * q ^ 3 = -(I * q ^ 3) by ring, mul_assoc, mul_comm (qPochhammerInf (-(I * q ^ 3)) _),
          pochInf_mul_neg h3, show (I * q ^ 3) ^ 2 = -q ^ 6 by rw [mul_pow, I_sq]; ring,
          show (q ^ 3) ^ 2 = q ^ 6 by ring]
        ring
      have hIne : (1 + I) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
      rw [hden, e3, e6, e12, hmn6]
      field_simp
      try ring
    · -- ψ
      simp only [muDictTheta, muDictSigma, muDictAlpha, ← hqdef]
      rw [hq4, show (q ^ 4) ^ 3 = q ^ 12 by ring, show q ^ 12 / q ^ 3 = q ^ 9 by rw [div_eq_iff (pow_ne_zero _ hqne)]; ring,
        ← heo6, htinv 27 _ (by push_cast; ring), e3, e6, e12, heo3]
      field_simp
      try ring
    · -- ω
      simp only [muDictTheta, muDictSigma, muDictAlpha, ← hqdef]
      rw [hq2]
      exact homrho
    · -- ρ
      simp only [muDictTheta, muDictSigma, muDictAlpha, ← hqdef]
      rw [hq2, show cexp (2 * π * I * (1 / 3 + τ)) ^ 3 = q ^ 3 by
        rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * π * I * (1 / 3 + τ)) =
          (1 : ℕ) * (2 * π * I) + (3 : ℕ) * (2 * π * I * τ) by push_cast; ring, Complex.exp_add,
          Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul, ← hqdef, one_mul]]
      exact homrho
    · -- ν
      simp only [muDictTheta, muDictSigma, muDictAlpha, ← hqdef]
      set p : ℂ := cexp (π * I * τ) with hpdef
      have hpne : p ≠ 0 := Complex.exp_ne_zero _
      have hqp : q = p ^ 2 := by
        rw [hqdef, hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hw' : cexp (2 * π * I * (1 / 4 + τ / 2)) ^ 3 = -I * p ^ 3 := by
        rw [show 2 * π * I * (1 / 4 + τ / 2) = π / 2 * I + π * I * τ by ring, Complex.exp_add,
          Complex.exp_pi_div_two_mul_I, ← hpdef, mul_pow, pow_succ I 2, I_sq]
        ring
      have hden : qPochhammerInf (-I * p ^ 3) (q ^ 3) *
          qPochhammerInf (q ^ 3 / (-I * p ^ 3)) (q ^ 3) = qPochhammerInf (-q ^ 3) (q ^ 6) := by
        rw [show q ^ 3 / (-I * p ^ 3) = I * p ^ 3 by
              rw [hqp, div_eq_iff (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (pow_ne_zero 3 hpne))]
              linear_combination p ^ 6 * I_sq,
          show -I * p ^ 3 = -(I * p ^ 3) by ring, mul_comm, pochInf_mul_neg h3,
          show (I * p ^ 3) ^ 2 = -q ^ 3 by rw [mul_pow, I_sq, hqp]; ring,
          show (q ^ 3) ^ 2 = q ^ 6 by ring]
      -- Euler: `(q⁶; q¹²)_∞ (-q⁶; q⁶)_∞ = 1`, and `(q³; q⁶)_∞ (-q³; q⁶)_∞ = (q⁶; q¹²)_∞`
      have hAM : qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (-q ^ 3) (q ^ 6) =
          qPochhammerInf (q ^ 6) (q ^ 12) := by
        rw [pochInf_mul_neg h6, show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 6) ^ 2 = q ^ 12 by ring]
      have hEul : qPochhammerInf (q ^ 6) (q ^ 12) * qPochhammerInf (-q ^ 6) (q ^ 6) = 1 := by
        have h1 : qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf (-q ^ 6) (q ^ 6) =
            qPochhammerInf (q ^ 12) (q ^ 12) := hmn6.symm
        have h2 : qPochhammerInf (q ^ 6) (q ^ 6) =
            qPochhammerInf (q ^ 6) (q ^ 12) * qPochhammerInf (q ^ 12) (q ^ 12) := by
          rw [pochInf_even_odd (a := q ^ 6) h6, show (q ^ 6) ^ 2 = q ^ 12 by ring,
            show q ^ 6 * q ^ 6 = q ^ 12 by ring]
        rw [h2] at h1
        have h3' : qPochhammerInf (q ^ 12) (q ^ 12) *
            (qPochhammerInf (q ^ 6) (q ^ 12) * qPochhammerInf (-q ^ 6) (q ^ 6)) =
            qPochhammerInf (q ^ 12) (q ^ 12) * 1 := by linear_combination h1
        exact mul_left_cancel₀ hP12 h3'
      have hM : qPochhammerInf (-q ^ 3) (q ^ 6) =
          (qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (-q ^ 6) (q ^ 6))⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by rw [← hEul, ← hAM]; ring)
      rw [hw', hden, hM, htinv 9 _ (by push_cast; ring), e3, e6, e12, hmn6, heo3]
      field_simp
      try ring
  · have h3τ : 0 < (3 * τ).im := by simp; linarith
    have h6τ : 0 < (6 * τ).im := by simp; linarith
    -- lattice non-membership by imaginary parts
    have hlat : ∀ (u T : ℂ) (a b : ℕ), 0 < b → (∀ n : ℤ, (a : ℤ) ≠ n * b) →
        u.im = a * τ.im → T.im = b * τ.im → u ∉ MockTheta.LerchSums.lattice T := by
      intro u T a b _ hab hu hT ⟨n, m, h⟩
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero, hu, hT] at him
      exact hab n (im_ratio hτ (by push_cast; linarith))
    have hhalf : (1 / 2 : ℂ) ∉ MockTheta.LerchSums.lattice (3 * τ) := by
      rintro ⟨n, m, h⟩
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero] at him
      have hn : (n : ℝ) = 0 := by
        simp at him
        rcases him with h | h
        · exact_mod_cast h
        · exact absurd h hτ.ne'
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, hn,
        zero_mul, sub_zero, zero_add] at hre
      norm_num at hre
      have : (1 : ℝ) = 2 * m := by linarith
      have : (1 : ℤ) = 2 * m := by exact_mod_cast this
      omega
    have hτ3 : τ ∉ MockTheta.LerchSums.lattice (3 * τ) :=
      hlat τ (3 * τ) 1 3 (by norm_num) (fun n h ↦ by omega) (by simp) (by simp)
    have h3τ6 : 3 * τ ∉ MockTheta.LerchSums.lattice (6 * τ) :=
      hlat _ _ 3 6 (by norm_num) (fun n h ↦ by omega) (by simp) (by simp)
    have h2τ6 : 2 * τ ∉ MockTheta.LerchSums.lattice (6 * τ) :=
      hlat _ _ 2 6 (by norm_num) (fun n h ↦ by omega) (by simp) (by simp)
    -- integer shifts of `μ`
    have hshift : ∀ (u v T : ℂ), 0 < T.im → u ∉ MockTheta.LerchSums.lattice T →
        v ∉ MockTheta.LerchSums.lattice T → ∀ k : ℤ,
        lerchMu (u + k) v T = (-1 : ℂ) ^ k * lerchMu u v T := by
      intro u v T hT hu hv k
      have := (lerchMu_shift hT hu hv).1 0 k
      simpa [lerchShiftEps, lerchShiftTheta] using this
    have hz3 := zeta3_sq
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- B_f
      have hc := (g3_collapse_to_mu (σ := τ) (α := 1 / 2) hτ (hw .f) (m := 1) (n := -3)
        (by push_cast; ring)).2.2 rfl ⟨-2, by norm_num⟩
      simp only [muDictB, muDictAlpha, muDictSigma]
      rw [hc]
      have hμ : lerchMu (3 * (1 / 2)) τ (3 * τ) = -lerchMu (1 / 2) τ (3 * τ) := by
        have := hshift (1 / 2) τ (3 * τ) h3τ hhalf hτ3 1
        rw [show (3 : ℂ) * (1 / 2) = 1 / 2 + ((1 : ℤ) : ℂ) by push_cast; ring, this]
        simp
      have hζ : cexp (2 * π * I * (1 / 2)) = -1 := by
        rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
      have h32 : cexp (3 * π * I * (1 / 2)) = -I := by
        rw [show 3 * π * I * (1 / 2 : ℂ) = π * I + π / 2 * I by ring, Complex.exp_add,
          Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
      rw [hμ, hζ, h32]
      linear_combination (-cexp (π * I * τ / 4)) * I_sq
    · -- B_χ
      have hc := (g3_collapse_to_mu (σ := τ) (α := 5 / 6) hτ (hw .chi) (m := 1) (n := -5)
        (by push_cast; ring)).2.2 rfl ⟨-3, by norm_num⟩
      simp only [muDictB, muDictAlpha, muDictSigma]
      rw [hc]
      have hμ : lerchMu (3 * (5 / 6)) τ (3 * τ) = lerchMu (1 / 2) τ (3 * τ) := by
        have := hshift (1 / 2) τ (3 * τ) h3τ hhalf hτ3 2
        rw [show (3 : ℂ) * (5 / 6) = 1 / 2 + ((2 : ℤ) : ℂ) by push_cast; ring, this]
        simp
      have hζ : cexp (2 * π * I * (5 / 6)) = -zeta 3 := by
        rw [zeta, show 2 * π * I * (5 / 6 : ℂ) = π * I + 2 * π * I / ((3 : ℕ) : ℂ) by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have h52 : cexp (3 * π * I * (5 / 6)) = I := by
        rw [show 3 * π * I * (5 / 6 : ℂ) = (1 : ℕ) * (2 * π * I) + π / 2 * I by push_cast; ring,
          Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_div_two_mul_I, one_mul]
      have hπ3 : cexp (π * I / 3) = -zeta 3 ^ 2 := by
        rw [zeta, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (2 * π * I / ((3 : ℕ) : ℂ)) =
          π * I + π * I / 3 by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [hμ, hζ, h52, hπ3]
      linear_combination (-(1 + zeta 3 ^ 2 * (zeta 3 - 1)) * lerchMu (1 / 2) τ (3 * τ)) * hz3 +
        (zeta 3 ^ 2 * cexp (π * I * τ / 4)) * I_sq
    · -- B_ω
      have hc := (g3_collapse_to_mu (σ := 2 * τ) (α := τ) (by simp; linarith) (hw .omega)
        (m := 0) (n := 0) (by push_cast; ring)).2.1 rfl
      simp only [muDictB, muDictAlpha, muDictSigma]
      rw [hc, ← hqdef, show (3 : ℂ) * (2 * τ) = 6 * τ by ring,
        show cexp (-π * I * (2 * τ)) = q⁻¹ by rw [hqdef, ← Complex.exp_neg]; congr 1; ring]
      field_simp
      ring
    · -- B_ρ
      have hc := (g3_collapse_to_mu (σ := 2 * τ) (α := 1 / 3 + τ) (by simp; linarith) (hw .rho)
        (m := 0) (n := -2) (by push_cast; ring)).2.1 rfl
      simp only [muDictB, muDictAlpha, muDictSigma]
      rw [hc, show (3 : ℂ) * (2 * τ) = 6 * τ by ring]
      have hμ : lerchMu (3 * (1 / 3 + τ)) (2 * τ) (6 * τ) = -lerchMu (3 * τ) (2 * τ) (6 * τ) := by
        have := hshift (3 * τ) (2 * τ) (6 * τ) h6τ h3τ6 h2τ6 1
        rw [show (3 : ℂ) * (1 / 3 + τ) = 3 * τ + ((1 : ℤ) : ℂ) by push_cast; ring, this]
        simp
      have hζ : cexp (2 * π * I * (1 / 3 + τ)) = zeta 3 * q := by
        rw [zeta, hqdef, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hμ, hζ, show cexp (-π * I * (2 * τ)) = q⁻¹ by rw [hqdef, ← Complex.exp_neg]; congr 1; ring,
        show ((-1 : ℂ) ^ (-2 : ℤ)) = 1 by norm_num]
      have hqinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hqne
      linear_combination (-q * lerchMu (3 * τ) (2 * τ) (6 * τ)) * hz3 +
        (-(zeta 3 ^ 2) * q * lerchMu (3 * τ) (2 * τ) (6 * τ)) * hqinv

/-! ### Row 3.9.2: The seven `g₃`-forms (`p2:thm:murep`) -/

section G3Forms

/-- **Theorem 3.9.2** (`p2:thm:murep`). Let `τ ∈ ℍ`, `q = e^{2πiτ}`, `√q = e^{πiτ}`,
`ζ₃ = e^{2πi/3}`. Then
`f = 2 - 2g₃(-1; q)`, `φ = (1-i)(1 + i g₃(i; q))`, `ψ = q g₃(q; q⁴)`,
`χ = (1+ζ₃)(1 - ζ₃ g₃(-ζ₃; q))`, `ω = g₃(q; q²)`, `ν = g₃(i√q; q)`, `ρ = g₃(ζ₃q; q²)`. -/
theorem thirdOrder_g3_forms {τ : ℂ} (hτ : 0 < τ.im) :
    thirdOrder .f (cexp (2 * π * I * τ)) = 2 - 2 * g3 (-1) (cexp (2 * π * I * τ)) ∧
    thirdOrder .phi (cexp (2 * π * I * τ)) = (1 - I) * (1 + I * g3 I (cexp (2 * π * I * τ))) ∧
    thirdOrder .psi (cexp (2 * π * I * τ)) =
      cexp (2 * π * I * τ) * g3 (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ) ^ 4) ∧
    thirdOrder .chi (cexp (2 * π * I * τ)) =
      (1 + zeta 3) * (1 - zeta 3 * g3 (-zeta 3) (cexp (2 * π * I * τ))) ∧
    thirdOrder .omega (cexp (2 * π * I * τ)) =
      g3 (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ) ^ 2) ∧
    thirdOrder .nu (cexp (2 * π * I * τ)) =
      g3 (I * cexp (π * I * τ)) (cexp (2 * π * I * τ)) ∧
    thirdOrder .rho (cexp (2 * π * I * τ)) =
      g3 (zeta 3 * cexp (2 * π * I * τ)) (cexp (2 * π * I * τ) ^ 2) := by
  set q : ℂ := cexp (2 * π * I * τ) with hqdef
  have hqne : q ≠ 0 := Complex.exp_ne_zero _
  have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hqne
  have hq1 : ‖q‖ < 1 := by
    rw [hqdef, Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_lt_exp.2
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.pi_pos]
  have hqle : ‖q‖ ≤ 1 := hq1.le
  have hpow : ∀ k : ℕ, 0 < k → ‖q ^ k‖ < 1 := fun k hk ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 hk.ne'
  have hpow0 : ∀ k : ℕ, 0 < k → 0 < ‖q ^ k‖ := fun k _ ↦ by rw [norm_pow]; positivity
  obtain ⟨homega, hf⟩ := g3_omega_f hq0 hq1
  -- φ
  have hphi : thirdOrder .phi q = (1 - I) * (1 + I * g3 I q) := by
    have h := MockTheta.SeventeenFunctions.master_g3_form hq0 hq1 I_ne_zero
      (ne_zpow_of_norm_one hq0 hq1 (by simp) fun h ↦ by simpa using congrArg Complex.im h)
    rw [g3Fn_eq_g3] at h
    rw [← h]
    unfold thirdOrder
    refine tsum_congr fun n ↦ ?_
    simp only [thirdOrderTerm]
    congr 1
    unfold qPochhammer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [div_I]
    linear_combination (q * q ^ k) ^ 2 * I_sq
  -- χ
  have hchi : thirdOrder .chi q = (1 + zeta 3) * (1 - zeta 3 * g3 (-zeta 3) q) := by
    have hx1 : -zeta 3 ≠ 1 := fun h ↦ by
      have : zeta 3 = -1 := by linear_combination -h
      have h2 := zeta3_sq
      rw [this] at h2
      norm_num at h2
    have h := MockTheta.SeventeenFunctions.master_g3_form hq0 hq1 (neg_ne_zero.2 zeta3_ne_zero)
      (ne_zpow_of_norm_one hq0 hq1 (by rw [norm_neg, norm_zeta3]) hx1)
    rw [g3Fn_eq_g3] at h
    rw [show (1 + zeta 3) * (1 - zeta 3 * g3 (-zeta 3) q) =
      (1 - -zeta 3) * (1 + -zeta 3 * g3 (-zeta 3) q) by ring, ← h]
    unfold thirdOrder
    refine tsum_congr fun n ↦ ?_
    simp only [thirdOrderTerm]
    have hD : qPochhammer (-q ^ 3) (q ^ 3) n ≠ 0 :=
      poch_ne_zero_of_norm (by rw [norm_neg]; exact hpow 3 (by norm_num)) (hpow 3 (by norm_num)).le n
    have hkey : qPochhammer (-q) q n *
        (qPochhammer (-zeta 3 * q) q n * qPochhammer (q / -zeta 3) q n) =
        qPochhammer (-q ^ 3) (q ^ 3) n := by
      unfold qPochhammer
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [div_neg, div_eq_mul_inv, zeta3_inv]
      linear_combination -(1 + q * q ^ k) * (q * q ^ k) ^ 2 * zeta3_sq
    have hAB : qPochhammer (-zeta 3 * q) q n * qPochhammer (q / -zeta 3) q n ≠ 0 :=
      fun h0 ↦ hD (by rw [← hkey, h0, mul_zero])
    have hP : qPochhammer (-q) q n ≠ 0 := fun h0 ↦ hD (by rw [← hkey, h0, zero_mul])
    rw [← hkey]
    field_simp
  -- ψ
  have hpsi : thirdOrder .psi q = q * g3 q (q ^ 4) := by
    have hQ0 : 0 < ‖q ^ 4‖ := hpow0 4 (by norm_num)
    have hQ1 : ‖q ^ 4‖ < 1 := hpow 4 (by norm_num)
    have hx : ∀ n : ℤ, q ≠ (q ^ 4) ^ n := fun n h ↦ by
      have h' := congrArg norm h
      rw [norm_zpow, norm_pow, ← zpow_natCast, ← zpow_mul] at h'
      have := zpow_norm_inj hq0 hq1 (a := 1) (b := (4 : ℕ) * n) (by rw [zpow_one]; exact h')
      omega
    obtain ⟨-, -, hser⟩ := g3_series_eq_appellLerch hQ0 hQ1 hqne hx
    rw [← hser, g3Series, ← tsum_mul_left]
    have hsum := (thirdOrder_summable .psi hq1).of_norm
    have hev : Summable fun k ↦ thirdOrderTerm .psi q (2 * k) :=
      hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have hod : Summable fun k ↦ thirdOrderTerm .psi q (2 * k + 1) :=
      hsum.comp_injective fun a b h ↦ by simpa using h
    unfold thirdOrder
    rw [← tsum_even_add_odd hev hod, ← hev.tsum_add hod]
    refine tsum_congr fun n ↦ ?_
    simp only [thirdOrderTerm]
    rw [show q ^ 4 / q = q ^ 3 by field_simp, poch_q4_split]
    have hE : qPochhammer q (q ^ 2) (2 * n + 1) ≠ 0 :=
      poch_ne_zero_of_norm hq1 (hpow 2 (by norm_num)).le _
    have hF : (1 - q * (q ^ 2) ^ (2 * n + 1)) ≠ 0 := fun h0 ↦ by
      have h1 : ‖q * (q ^ 2) ^ (2 * n + 1)‖ < 1 := by
        rw [← pow_mul, ← pow_succ']; exact hpow _ (by omega)
      rw [show q * (q ^ 2) ^ (2 * n + 1) = 1 by linear_combination -h0, norm_one] at h1
      exact lt_irrefl _ h1
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 2 * n + 1 + 1 = 2 * n + 1 + 1 from rfl]
    simp only [MockTheta.BaileyChain.qPochhammer, Finset.prod_range_succ] at hE ⊢
    rw [show (∏ k ∈ Finset.range (2 * n), (1 - q * (q ^ 2) ^ k)) * (1 - q * (q ^ 2) ^ (2 * n)) =
      qPochhammer q (q ^ 2) (2 * n + 1) by simp [MockTheta.BaileyChain.qPochhammer, Finset.prod_range_succ]]
      at hE ⊢
    field_simp
    ring
  -- ν
  have hnu : thirdOrder .nu q = g3 (I * cexp (π * I * τ)) q := by
    set p : ℂ := cexp (π * I * τ) with hpdef
    have hpne : p ≠ 0 := Complex.exp_ne_zero _
    have hqp : q = p ^ 2 := by
      rw [hqdef, hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hx0 : I * p ≠ 0 := mul_ne_zero I_ne_zero hpne
    have hx : ∀ n : ℤ, I * p ≠ q ^ n := fun n h ↦ by
      have h' := congrArg (fun z ↦ ‖z‖ ^ 2) h
      simp only [norm_mul, Complex.norm_I, one_mul, ← norm_pow, ← hqp, norm_zpow] at h'
      rw [← zpow_natCast, ← zpow_mul] at h'
      have := zpow_norm_inj hq0 hq1 (a := 1) (b := n * (2 : ℕ)) (by rw [zpow_one]; exact h')
      omega
    obtain ⟨-, -, hser⟩ := g3_series_eq_appellLerch hq0 hq1 hx0 hx
    rw [← hser, g3Series]
    unfold thirdOrder
    refine tsum_congr fun n ↦ ?_
    simp only [thirdOrderTerm]
    congr 1
    have hdiv : q / (I * p) = -I * p := by
      rw [div_eq_iff hx0, hqp]; linear_combination p ^ 2 * I_sq
    unfold qPochhammer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hdiv, hqp]
    linear_combination (p * (p ^ 2) ^ k) ^ 2 * I_sq
  -- ρ
  have hrho : thirdOrder .rho q = g3 (zeta 3 * q) (q ^ 2) := by
    have hQ0 : 0 < ‖q ^ 2‖ := hpow0 2 (by norm_num)
    have hQ1 : ‖q ^ 2‖ < 1 := hpow 2 (by norm_num)
    have hx0 : zeta 3 * q ≠ 0 := mul_ne_zero zeta3_ne_zero hqne
    have hx : ∀ n : ℤ, zeta 3 * q ≠ (q ^ 2) ^ n := fun n h ↦ by
      have h' := congrArg norm h
      rw [norm_mul, norm_zeta3, one_mul, norm_zpow, norm_pow, ← zpow_natCast, ← zpow_mul] at h'
      have := zpow_norm_inj hq0 hq1 (a := 1) (b := (2 : ℕ) * n) (by rw [zpow_one]; exact h')
      omega
    obtain ⟨-, -, hser⟩ := g3_series_eq_appellLerch hQ0 hQ1 hx0 hx
    rw [← hser, g3Series]
    unfold thirdOrder
    refine tsum_congr fun n ↦ ?_
    simp only [thirdOrderTerm]
    have hD : qPochhammer (q ^ 3) (q ^ 6) (n + 1) ≠ 0 :=
      poch_ne_zero_of_norm (hpow 3 (by norm_num)) (hpow 6 (by norm_num)).le _
    have hdiv : q ^ 2 / (zeta 3 * q) = q * (-1 - zeta 3) := by
      rw [← zeta3_inv]; field_simp
    have hkey : qPochhammer q (q ^ 2) (n + 1) *
        (qPochhammer (zeta 3 * q) (q ^ 2) (n + 1) *
          qPochhammer (q ^ 2 / (zeta 3 * q)) (q ^ 2) (n + 1)) =
        qPochhammer (q ^ 3) (q ^ 6) (n + 1) := by
      unfold qPochhammer
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hdiv]
      linear_combination -(1 - q * (q ^ 2) ^ k) * (q * (q ^ 2) ^ k) ^ 2 * zeta3_sq
    have hAB : qPochhammer (zeta 3 * q) (q ^ 2) (n + 1) *
        qPochhammer (q ^ 2 / (zeta 3 * q)) (q ^ 2) (n + 1) ≠ 0 :=
      fun h0 ↦ hD (by rw [← hkey, h0, mul_zero])
    have hP : qPochhammer q (q ^ 2) (n + 1) ≠ 0 := fun h0 ↦ hD (by rw [← hkey, h0, zero_mul])
    rw [← hkey, ← pow_mul, mul_div_assoc, div_mul_eq_div_div, div_self hP, one_div, ← mul_assoc,
      ← div_eq_mul_inv]
  exact ⟨hf, hphi, hpsi, hchi, homega, hnu, hrho⟩

end G3Forms

end MockTheta.ThirdOrder
