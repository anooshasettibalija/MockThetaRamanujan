import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.LerchSums.All
import MockTheta.BaileyChain.Bailey
import MockTheta.ThirdOrder.Defs

/-!
# Hecke-type (Appell–Lerch) representations

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.2 Hecke-type (Appell–Lerch) representations (first half: Proposition
`p2:prop:f-appell` through Theorem `p2:thm:g3hecke`).

Euler's pentagonal number theorem and `ϑ(σ; 3σ)`, the Appell sums `A`, `B` with `A + B = (q; q)_∞`,
the limiting Bailey sum, the Bailey pairs behind Watson's master identity and behind `g₃`, the
Appell–Lerch form of `f(q)`, the identities `ω(q) = g₃(q; q²)`, `f(q) = 2 - 2 g₃(-1; q)`, and the
Hecke-type form of the series `𝗀₃(x; q)`. Every bilateral sum that appears in an identity is
accompanied by its (absolute) summability, so no identity can hold through a junk `tsum`.

## Main declarations
* `MockTheta.ThirdOrder.f_eq_appellLerch` — Proposition `p2:prop:f-appell`: `f(q) = (2/(q)_∞) ∑_n (-1)^n q^{n(3n+1)/2} / (1 + q^n)`.
* `MockTheta.ThirdOrder.pentagonal`, `MockTheta.ThirdOrder.jacobiTheta_at_sigma_three_sigma` — Lemma
  `p2:lem:pentagonal`.
* `MockTheta.ThirdOrder.appellForms_linked` — Lemma `p2:lem:AB`; `appell_AB_equiv` is Corollary `p2:cor:AB`.
* `MockTheta.ThirdOrder.watson_master` — Theorem `p2:thm:master`.
* `MockTheta.ThirdOrder.bailey_sum_limit` — Lemma `p2:lem:blsum`.
* `MockTheta.ThirdOrder.baileyPair_watson` — Lemma `p2:lem:bpz`.
* `MockTheta.ThirdOrder.g3_omega_f` — Proposition `p2:prop:g3`.
* `MockTheta.ThirdOrder.baileyPair_g3` — Lemma `p2:lem:bpx`.
* `MockTheta.ThirdOrder.g3_series_eq_appellLerch` — Theorem `p2:thm:g3hecke` (series `g3Series`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.2.1`, `3.2.2`, `3.2.3`,
`3.2.4`, `3.2.5`, `3.2.6`, `3.2.7`, `3.2.11`, `3.2.12`, `3.2.13`.
-/

namespace MockTheta.ThirdOrder

open Complex Real
open MockTheta.BaileyChain (qPochhammer qPochhammerInf BaileyPair)

/-! ### Row 3.2.3 (definitions): the two Appell–Lerch sums `A`, `B` (`p2:lem:AB`) -/

/-- Summand of `A = ∑_{n ∈ ℤ} (-1)^n q^{n(3n+1)/2} / (1 + q^n)` (`p2:lem:AB`, `p2:prop:f-appell`). -/
noncomputable def appellATerm (q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n)

/-- Summand of `B = ∑_{n ∈ ℤ} (-1)^n q^{3n(n+1)/2} / (1 + q^n)` (`p2:lem:AB`). -/
noncomputable def appellBTerm (q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 + q ^ n)

/-! ### Row 3.2.2: Euler's pentagonal number theorem and `ϑ(σ; 3σ)` (`p2:lem:pentagonal`) -/

/-- `(Q;Q)_∞ = ∏_{n ≥ 0} (1 - Q^{3n+1})(1 - Q^{3n+2})(1 - Q^{3n+3})`. -/
private lemma qPochhammerInf_self_mod3 {Q : ℂ} (hq : ‖Q‖ < 1) :
    HasProd (fun n : ℕ ↦ (1 - Q * Q ^ (3 * n)) * (1 - Q * Q ^ (3 * n + 1)) *
      (1 - Q * Q ^ (3 * n + 2))) (qPochhammerInf Q Q) := by
  have h := (MockTheta.BaileyChain.multipliable_qPochhammerInf Q hq).hasProd
  let e : ℕ × Fin 3 ≃ ℕ :=
    { toFun := fun p ↦ 3 * p.1 + p.2
      invFun := fun k ↦ (k / 3, ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun p ↦ by
        rcases p with ⟨n, r, hr⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq]
        constructor <;> omega
      right_inv := fun k ↦ by simp only; omega }
  have h2 : HasProd ((fun k : ℕ ↦ 1 - Q * Q ^ k) ∘ e) (qPochhammerInf Q Q) :=
    (e.hasProd_iff).2 h
  refine h2.prod_fiberwise fun n ↦ ?_
  have key : (∏ r : Fin 3, ((fun k : ℕ ↦ 1 - Q * Q ^ k) ∘ e) (n, r)) =
      (1 - Q * Q ^ (3 * n)) * (1 - Q * Q ^ (3 * n + 1)) * (1 - Q * Q ^ (3 * n + 2)) := by
    rw [Fin.prod_univ_three]
    rfl
  exact key ▸ hasProd_fintype _

/-- **Lemma 3.2.2(a)** (`p2:lem:pentagonal`). For `σ ∈ ℍ`, `Q = e^{2πiσ}`, `Q^{-1/8} = e^{-πiσ/4}`:
`ϑ(σ; 3σ) = -i Q^{-1/8} (Q; Q)_∞`. -/
theorem jacobiTheta_at_sigma_three_sigma {σ : ℂ} (hσ : 0 < σ.im) :
    LerchSums.jacobiTheta σ (3 * σ) =
      -I * cexp (-π * I * σ / 4) *
        qPochhammerInf (cexp (2 * π * I * σ)) (cexp (2 * π * I * σ)) := by
  have h3 : 0 < (3 * σ).im := by simp; linarith
  rw [LerchSums.jacobiTheta_triple_product σ (3 * σ) h3]
  set Q := cexp (2 * π * I * σ) with hQ
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖Q‖ < 1 := by
    rw [hQ, Complex.norm_exp, Real.exp_lt_one_iff]; simp; nlinarith [Real.pi_pos]
  have hQ3 : cexp (2 * π * I * (3 * σ)) = Q ^ 3 := by
    rw [hQ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hQ3, ← (qPochhammerInf_self_mod3 hq1).tprod_eq]
  have hpre : -I * cexp (π * I * (3 * σ) / 4) * cexp (-π * I * σ) = -I * cexp (-π * I * σ / 4) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hpre]
  refine congrArg (fun P ↦ -I * cexp (-π * I * σ / 4) * P) (tprod_congr fun n ↦ ?_)
  have e1 : (Q ^ 3) ^ n = Q ^ (3 * n) := (pow_mul Q 3 n).symm
  have e2 : (Q ^ 3) ^ (n + 1) = Q ^ (3 * n) * Q ^ 3 := by rw [pow_succ, e1]
  have e3 : Q⁻¹ * (Q ^ (3 * n) * Q ^ 3) = Q ^ (3 * n) * Q ^ 2 := by
    field_simp
  rw [e2, e1, e3, pow_succ, pow_add]
  ring

private lemma pent_cast (m : ℤ) : (((m * (3 * m + 1) / 2 : ℤ)) : ℂ) = m * (3 * m + 1) / 2 := by
  have h2 : (2 : ℤ) ∣ m * (3 * m + 1) := by
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (3 * m + 1), by rw [hk]; ring⟩
    · exact ⟨m * (3 * k + 2), by rw [hk]; ring⟩
  rw [Int.cast_div h2 (by norm_num)]; push_cast; ring

private lemma exp_zpow (x : ℂ) (k : ℤ) : cexp x ^ k = cexp (k * x) := (Complex.exp_int_mul x k).symm

/-- The `(-m-1)`-th term of `ϑ(σ; 3σ)`. -/
private lemma thetaTerm_pent (σ : ℂ) (m : ℤ) :
    LerchSums.jacobiThetaTerm (-m - 1) σ (3 * σ) =
      -I * cexp (-π * I * σ / 4) *
        ((-1 : ℂ) ^ m * cexp (2 * π * I * σ) ^ (m * (3 * m + 1) / 2)) := by
  have hm1 : (-1 : ℂ) = cexp (-π * I) := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hI : -I = cexp (-π * I / 2) := by
    rw [show -π * I / 2 = -(π / 2 * I) by ring, Complex.exp_neg, ← Complex.cos_add_sin_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [hm1, exp_zpow, exp_zpow, pent_cast, hI, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, LerchSums.jacobiThetaTerm]
  congr 1
  push_cast
  ring

/-- **Lemma 3.2.2(b), (c)** (`p2:lem:pentagonal`).
(b) Euler's pentagonal number theorem: `∑_{n ∈ ℤ} (-1)^n Q^{n(3n+1)/2} = (Q; Q)_∞` for `|Q| < 1`
(the exponents `n(3n+1)/2` are non-negative, so `Q = 0` is allowed).
(c) `η(σ) = ∑_{k ∈ ℤ} (-1)^k e^{2πiσ(6k+1)²/24}` for `σ ∈ ℍ`. -/
theorem pentagonal :
    (∀ Q : ℂ, ‖Q‖ < 1 →
      HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2)) (qPochhammerInf Q Q)) ∧
    (∀ σ : ℂ, 0 < σ.im →
      HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ k * cexp (2 * π * I * σ * ((6 * k + 1 : ℤ) : ℂ) ^ 2 / 24))
        (LerchSums.eta σ)) := by
  -- the pentagonal series for `Q = e^{2πiσ}`
  have hpentσ : ∀ σ : ℂ, 0 < σ.im →
      HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (2 * π * I * σ) ^ (n * (3 * n + 1) / 2))
        (qPochhammerInf (cexp (2 * π * I * σ)) (cexp (2 * π * I * σ))) := by
    intro σ hσ
    have h3 : 3 * σ.im ≤ (3 * σ).im := by simp
    have hS := (LerchSums.jacobiTheta_summable (c := |σ.im| + 1) (ε := 3 * σ.im) (by positivity)
      (by linarith) (z := σ) (τ := 3 * σ) (by linarith) h3).of_norm.hasSum
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight 1)
    have hS' := (e.hasSum_iff).2 hS
    have he : ∀ m, e m = -m - 1 := fun m ↦ rfl
    simp only [Function.comp_def, he, thetaTerm_pent] at hS'
    have hval : ∑' n : ℤ, LerchSums.jacobiThetaTerm n σ (3 * σ) = _ :=
      jacobiTheta_at_sigma_three_sigma hσ
    rw [hval] at hS'
    have hc : -I * cexp (-π * I * σ / 4) ≠ 0 := mul_ne_zero (by simp) (Complex.exp_ne_zero _)
    have := hS'.mul_left (-I * cexp (-π * I * σ / 4))⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at this
    exact this
  refine ⟨fun Q hQ ↦ ?_, fun σ hσ ↦ ?_⟩
  · rcases eq_or_ne Q 0 with rfl | hQ0
    · have h1 : qPochhammerInf 0 0 = 1 := by simp [MockTheta.BaileyChain.qPochhammerInf]
      rw [h1]
      convert hasSum_single (f := fun n : ℤ ↦ (-1 : ℂ) ^ n * (0 : ℂ) ^ (n * (3 * n + 1) / 2))
        0 fun n hn ↦ ?_ using 1
      · simp
      · have : n * (3 * n + 1) / 2 ≠ 0 := by
          intro h
          have h0 : 0 ≤ n * (3 * n + 1) := by
            rcases le_or_gt 0 n with h' | h' <;> nlinarith
          have : n * (3 * n + 1) < 2 := by omega
          rcases lt_trichotomy n 0 with h' | h' | h'
          · nlinarith
          · exact hn h'
          · nlinarith
        simp [zero_zpow _ this]
    · set σ := Complex.log Q / (2 * π * I) with hσdef
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hQσ : cexp (2 * π * I * σ) = Q := by
        rw [hσdef, mul_div_cancel₀ _ hpi, Complex.exp_log hQ0]
      have hσ : 0 < σ.im := by
        have hlog : Real.log ‖Q‖ < 0 := Real.log_neg (norm_pos_iff.2 hQ0) hQ
        simp [hσdef, Complex.div_im, Complex.log_re, Complex.normSq_apply]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlog (by positivity)) (by positivity)
      have := hpentσ σ hσ
      rwa [hQσ] at this
  · have hQ := hpentσ σ hσ
    have h := hQ.mul_left (cexp (2 * π * I * σ / 24))
    have heta : LerchSums.eta σ = cexp (2 * π * I * σ / 24) *
        qPochhammerInf (cexp (2 * π * I * σ)) (cexp (2 * π * I * σ)) := by
      rw [LerchSums.eta, MockTheta.BaileyChain.qPochhammerInf]
      congr 1
      exact tprod_congr fun n ↦ by rw [pow_succ']
    rw [heta]
    convert h using 2 with k
    rw [exp_zpow, pent_cast, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-! ### Row 3.2.3: The two Appell forms differ by the pentagonal series (`p2:lem:AB`) -/

/-- Off a finite set, `‖1 - w qⁿ‖ ≥ 1/2`. -/
private lemma appell_den_ge {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hw0 : w ≠ 0) :
    ∀ᶠ n : ℤ in Filter.cofinite, (1 / 2 : ℝ) ≤ ‖1 - w * q ^ n‖ := by
  set r := ‖q‖
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < min (1 / (2 * ‖w‖)) (‖w‖ / 2) by
    positivity) hq1
  refine Filter.eventually_cofinite.2 ((Set.finite_Ioo (-(N : ℤ)) N).subset fun n hn ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hn
  simp only [Set.mem_Ioo]
  by_contra hout
  rcases le_or_gt (N : ℤ) n with h | h
  · have hn0 : 0 ≤ n := le_trans (by positivity) h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    have hmN : N ≤ m := by exact_mod_cast h
    have h1 : ‖w * q ^ (m : ℤ)‖ ≤ 1 / 2 := by
      rw [norm_mul, zpow_natCast, norm_pow]
      have h' : r ^ N < 1 / (2 * ‖w‖) := lt_of_lt_of_le hN (min_le_left _ _)
      calc ‖w‖ * r ^ m ≤ ‖w‖ * (1 / (2 * ‖w‖)) :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hq0.le hq1.le hmN).trans h'.le)
              hwn.le
        _ = 1 / 2 := by field_simp
    have := norm_sub_norm_le (1 : ℂ) (w * q ^ (m : ℤ))
    rw [norm_one] at this; linarith
  · have hnN : n ≤ -(N : ℤ) := by
      by_contra h'; exact hout ⟨by omega, h⟩
    have hn0 : n ≤ 0 := le_trans hnN (by simp)
    obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hn0
    subst hm
    have hmN : N ≤ m := by omega
    have h1 : 2 ≤ ‖w * q ^ (-(m : ℤ))‖ := by
      rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      have h' : r ^ N < ‖w‖ / 2 := lt_of_lt_of_le hN (min_le_right _ _)
      have hrm : 0 < r ^ m := pow_pos hq0 _
      rw [← div_eq_mul_inv, le_div_iff₀ hrm]
      nlinarith [pow_le_pow_of_le_one hq0.le hq1.le hmN]
    have := norm_sub_norm_le (w * q ^ (-(m : ℤ))) (1 : ℂ)
    rw [norm_one, norm_sub_rev] at this; linarith

/-- Summability of `(-1)^n q^{e(n)} / (1 + qⁿ)` when `e(n) ≥ |n| - c`. -/
private lemma appell_summable {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (e : ℤ → ℤ) (c : ℕ)
    (he : ∀ n, |n| - c ≤ e n) :
    Summable (fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ e n / (1 + q ^ n)‖) := by
  set r := ‖q‖ with hr
  have hgeo : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hq0.le hq1
  have hmaj : Summable (fun n : ℤ ↦ 2 * r⁻¹ ^ c * r ^ n.natAbs) := by
    refine Summable.mul_left _ (Summable.of_nat_of_neg ?_ ?_)
    · simpa using hgeo
    · simpa using hgeo
  refine Summable.of_norm_bounded_eventually hmaj ?_
  filter_upwards [appell_den_ge hq0 hq1 (neg_ne_zero.2 one_ne_zero : (-1 : ℂ) ≠ 0)] with n hn
  rw [norm_norm]
  rw [show (1 : ℂ) - -1 * q ^ n = 1 + q ^ n by ring] at hn
  have hE : r ^ e n ≤ r⁻¹ ^ c * r ^ n.natAbs := by
    calc r ^ e n ≤ r ^ (|n| - c) := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (he n)
      _ = r⁻¹ ^ c * r ^ n.natAbs := by
          rw [zpow_sub₀ hq0.ne', Int.abs_eq_natAbs, zpow_natCast, zpow_natCast, inv_pow]; ring
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
  have hpos : 0 < ‖1 + q ^ n‖ := by linarith
  rw [div_le_iff₀ hpos, ← hr]
  nlinarith [mul_nonneg (mul_nonneg (pow_pos (inv_pos.2 hq0) c).le (pow_pos hq0 n.natAbs).le)
    (by linarith : (0:ℝ) ≤ 2 * ‖1 + q ^ n‖ - 1)]

private lemma pentExp_ge (n : ℤ) : |n| - (0 : ℕ) ≤ n * (3 * n + 1) / 2 := by
  have h2 : (2 : ℤ) ∣ n * (3 * n + 1) := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (3 * n + 1), by rw [hk]; ring⟩
    · exact ⟨n * (3 * k + 2), by rw [hk]; ring⟩
  obtain ⟨m, hm⟩ := h2
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast
  rcases le_or_gt 0 n with h | h
  · rw [abs_of_nonneg h]
    rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | h1
    · omega
    · nlinarith
  · rw [abs_of_neg h]; nlinarith

private lemma bExp_ge (n : ℤ) : |n| - (1 : ℕ) ≤ 3 * n * (n + 1) / 2 := by
  have h2 : (2 : ℤ) ∣ 3 * n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨3 * k * (n + 1), by rw [hk]; ring⟩
    · exact ⟨3 * n * (k + 1), by rw [hk]; ring⟩
  obtain ⟨m, hm⟩ := h2
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast
  rcases le_or_gt 0 n with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

/-- **Lemma 3.2.3** (`p2:lem:AB`). For `0 < |q| < 1`, the sums `A`, `B` converge absolutely and
`A + B = (q; q)_∞`. -/
theorem appellForms_linked {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ ‖appellATerm q n‖) ∧ Summable (fun n : ℤ ↦ ‖appellBTerm q n‖) ∧
      (∑' n : ℤ, appellATerm q n) + (∑' n : ℤ, appellBTerm q n) = qPochhammerInf q q := by
  have hA : Summable (fun n : ℤ ↦ ‖appellATerm q n‖) :=
    appell_summable hq0 hq1 (fun n ↦ n * (3 * n + 1) / 2) 0 pentExp_ge
  have hB : Summable (fun n : ℤ ↦ ‖appellBTerm q n‖) :=
    appell_summable hq0 hq1 (fun n ↦ 3 * n * (n + 1) / 2) 1 bExp_ge
  refine ⟨hA, hB, ?_⟩
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  rw [← hA.of_norm.tsum_add hB.of_norm, ← (pentagonal.1 q hq1).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hden : 1 + q ^ n ≠ 0 := by
    intro h
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num at h
    · have h1 : ‖q ^ n‖ = 1 := by rw [show q ^ n = -1 by linear_combination h]; simp
      rw [norm_zpow] at h1
      rcases lt_or_gt_of_ne hn with hn | hn
      · have := one_lt_zpow_of_neg₀ hq0 hq1 hn; linarith
      · have := zpow_lt_one₀ hq0 hq1 hn; linarith
  have hexp : 3 * n * (n + 1) / 2 = n * (3 * n + 1) / 2 + n := by
    rw [show 3 * n * (n + 1) = n * (3 * n + 1) + n * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero]
  unfold appellATerm appellBTerm
  rw [hexp, zpow_add₀ hq]
  field_simp

/-! ### Row 3.2.4: Equivalence of the two forms of `f` (`p2:cor:AB`) -/

/-- **Corollary 3.2.4** (`p2:cor:AB`). For `0 < |q| < 1`, Proposition 3.2.1
(`f = (2/(q)_∞) A`) and `f = 2 - 2 g₃(-1; q)` are equivalent. -/
theorem appell_AB_equiv {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (thirdOrder .f q = 2 / qPochhammerInf q q * ∑' n : ℤ, appellATerm q n) ↔
      (thirdOrder .f q = 2 - 2 * g3 (-1) q) := by
  obtain ⟨-, -, hAB⟩ := appellForms_linked hq0 hq1
  have hQ := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have hB : ∑' n : ℤ, g3Term (-1) q n = ∑' n : ℤ, appellBTerm q n :=
    tsum_congr fun n ↦ by simp only [g3Term, appellBTerm, neg_one_mul, sub_neg_eq_add]
  have key : 2 / qPochhammerInf q q * ∑' n : ℤ, appellATerm q n = 2 - 2 * g3 (-1) q := by
    rw [g3, hB]
    have hsum : ∑' n : ℤ, appellATerm q n = qPochhammerInf q q - ∑' n : ℤ, appellBTerm q n := by
      rw [← hAB]; ring
    rw [hsum]
    field_simp
  rw [key]

/-! ### Row 3.2.6: Limiting Bailey lemma, summed form (`p2:lem:blsum`) -/

/-- `∑ ‖aʳ q^{r²} c_r‖ < ∞` for bounded `c` and `‖q‖ < 1`. -/
private lemma summable_pow_sq_mul {a q : ℂ} (hq : ‖q‖ < 1) {c : ℕ → ℂ}
    (hc : ∃ M : ℝ, ∀ r, ‖c r‖ ≤ M) :
    Summable (fun r : ℕ ↦ ‖a ^ r * q ^ (r ^ 2) * c r‖) := by
  obtain ⟨M, hM⟩ := hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * (‖a‖ + 1)) by positivity) hq
  have hgeo : Summable (fun r : ℕ ↦ M * (1 / 2 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  refine Summable.of_norm_bounded_eventually hgeo ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop N] with r hr
  rw [norm_norm, norm_mul, norm_mul, norm_pow, norm_pow]
  have hqr : ‖q‖ ^ r ≤ ‖q‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hq.le hr
  have hbase : ‖a‖ * ‖q‖ ^ r ≤ 1 / 2 := by
    have h1 : ‖a‖ * ‖q‖ ^ r ≤ (‖a‖ + 1) * (1 / (2 * (‖a‖ + 1))) :=
      mul_le_mul (by linarith) (hqr.trans hN.le) (by positivity) (by positivity)
    have h2 : (‖a‖ + 1) * (1 / (2 * (‖a‖ + 1))) = 1 / 2 := by field_simp
    linarith
  have hpow : ‖a‖ ^ r * ‖q‖ ^ (r ^ 2) ≤ (1 / 2 : ℝ) ^ r := by
    rw [sq, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase r
  calc ‖a‖ ^ r * ‖q‖ ^ (r ^ 2) * ‖c r‖ ≤ (1 / 2 : ℝ) ^ r * M :=
        mul_le_mul hpow (hM r) (norm_nonneg _) (by positivity)
    _ = M * (1 / 2 : ℝ) ^ r := by ring

/-- **Lemma 3.2.6** (`p2:lem:blsum`). Let `(α, β)` be a Bailey pair relative to `a`
(`MockTheta.BaileyChain.BaileyPair`) with `α`, `β` bounded. For `|q| < 1` and `a q^m ≠ 1` (`m ≥ 1`),
`∑_{n≥0} a^n q^{n²} β_n = (1/(aq;q)_∞) ∑_{r≥0} a^r q^{r²} α_r` (both series converge). -/
theorem bailey_sum_limit {a q : ℂ} {α β : ℕ → ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ m : ℕ, a * q ^ (m + 1) ≠ 1) (hbp : BaileyPair a q α β)
    (hα : ∃ M : ℝ, ∀ r, ‖α r‖ ≤ M) (hβ : ∃ M : ℝ, ∀ n, ‖β n‖ ≤ M) :
    Summable (fun r : ℕ ↦ a ^ r * q ^ (r ^ 2) * α r) ∧
      HasSum (fun n : ℕ ↦ a ^ n * q ^ (n ^ 2) * β n)
        (1 / qPochhammerInf (a * q) q * ∑' r : ℕ, a ^ r * q ^ (r ^ 2) * α r) := by
  have hsα := summable_pow_sq_mul (a := a) hq hα
  have hsβ := summable_pow_sq_mul (a := a) hq hβ
  refine ⟨hsα.of_norm, ?_⟩
  have h0 := hbp 0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    MockTheta.BaileyChain.qPochhammer_zero, mul_one, div_one] at h0
  -- degenerate cases `a = 0`, `q = 0`: only the `0`-th terms survive
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_mul, MockTheta.BaileyChain.qPochhammerInf_zero_left,
      tsum_eq_single 0 (fun r hr ↦ by simp [zero_pow hr])]
    convert hasSum_single (f := fun n : ℕ ↦ (0 : ℂ) ^ n * q ^ (n ^ 2) * β n) 0
      (fun n hn ↦ by simp [zero_pow hn]) using 1
    simp [h0]
  by_cases hq0 : q = 0
  · subst hq0
    have hz : ∀ r : ℕ, r ≠ 0 → (0 : ℂ) ^ (r ^ 2) = 0 := fun r hr ↦ zero_pow (pow_ne_zero 2 hr)
    rw [mul_zero, MockTheta.BaileyChain.qPochhammerInf_zero_left,
      tsum_eq_single 0 (fun r hr ↦ by rw [hz r hr]; ring)]
    convert hasSum_single (f := fun n : ℕ ↦ a ^ n * (0 : ℂ) ^ (n ^ 2) * β n) 0
      (fun n hn ↦ by rw [hz n hn]; ring) using 1
    simp [h0]
  -- main case: let `N → ∞` in the limiting Bailey lemma
  have hbpN := MockTheta.BaileyChain.baileyLemma_limit hq0 hq ha0 ha hbp
  have ha' : ∀ k : ℕ, (a * q) * q ^ k ≠ 1 := by
    intro k; rw [mul_assoc, ← pow_succ']; exact ha k
  have hQinf_ne : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq
  have haQinf_ne : qPochhammerInf (a * q) q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_ne_zero hq ha'
  obtain ⟨MQ, hMQ_pos, hMQ⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hq
  obtain ⟨MaQ, hMaQ_pos, hMaQ⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq ha'
  set c : ℕ → ℂ := fun j ↦ a ^ j * q ^ (j ^ 2) with hc
  let F_L : ℕ → ℕ → ℂ := fun N j ↦ if j ≤ N then (c j / qPochhammer q q (N - j)) * β j else 0
  let F_R : ℕ → ℕ → ℂ := fun N r ↦
    if r ≤ N then c r * α r / (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) else 0
  have hFL_sum : ∀ N : ℕ, ∑' j : ℕ, F_L N j =
      ∑ j ∈ Finset.range (N + 1), (c j / qPochhammer q q (N - j)) * β j := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [F_L, hjN, ↓reduceIte]
    · intro j hj
      simp only [Finset.mem_range, not_lt] at hj
      have hnot : ¬ j ≤ N := by omega
      simp only [F_L, hnot, ↓reduceIte]
  have hFR_sum : ∀ N : ℕ, ∑' r : ℕ, F_R N r =
      ∑ r ∈ Finset.range (N + 1),
        c r * α r / (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [F_R, hrN, ↓reduceIte]
    · intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      have hnot : ¬ r ≤ N := by omega
      simp only [F_R, hnot, ↓reduceIte]
  have htend_L : Filter.Tendsto (fun N ↦ ∑' j : ℕ, F_L N j) Filter.atTop
      (nhds (∑' j : ℕ, (c j / qPochhammerInf q q) * β j)) := by
    refine tendsto_tsum_of_dominated_convergence (hsβ.mul_left MQ) (fun j ↦ ?_)
      (Filter.Eventually.of_forall fun N j ↦ ?_)
    · have hev : ∀ᶠ N in Filter.atTop, F_L N j = (c j / qPochhammer q q (N - j)) * β j := by
        filter_upwards [Filter.eventually_ge_atTop j] with N hN
        simp only [F_L, hN, ↓reduceIte]
      have hlim : Filter.Tendsto (fun N ↦ (c j / qPochhammer q q (N - j)) * β j)
          Filter.atTop (nhds ((c j / qPochhammerInf q q) * β j)) :=
        ((tendsto_const_nhds (x := c j)).div
          ((MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq).comp
            (Filter.tendsto_sub_atTop_nat j)) hQinf_ne).mul (tendsto_const_nhds (x := β j))
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    · dsimp only [F_L]
      split_ifs with h
      · rw [div_eq_mul_inv, mul_right_comm, norm_mul, mul_comm]
        gcongr
        exact hMQ (N - j)
      · rw [norm_zero]
        exact mul_nonneg hMQ_pos.le (norm_nonneg _)
  have htend_R : Filter.Tendsto (fun N ↦ ∑' r : ℕ, F_R N r) Filter.atTop
      (nhds (∑' r : ℕ, c r * α r / (qPochhammerInf q q * qPochhammerInf (a * q) q))) := by
    refine tendsto_tsum_of_dominated_convergence (hsα.mul_left (MQ * MaQ))
      (fun r ↦ ?_) (Filter.Eventually.of_forall fun N r ↦ ?_)
    · have hev : ∀ᶠ N in Filter.atTop, F_R N r =
          c r * α r / (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) := by
        filter_upwards [Filter.eventually_ge_atTop r] with N hN
        simp only [F_R, hN, ↓reduceIte]
      have hden : Filter.Tendsto
          (fun N ↦ qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) Filter.atTop
          (nhds (qPochhammerInf q q * qPochhammerInf (a * q) q)) :=
        ((MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq).comp
          (Filter.tendsto_sub_atTop_nat r)).mul
          ((MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (a * q) hq).comp
            (Filter.tendsto_add_atTop_nat r))
      exact ((tendsto_const_nhds (x := c r * α r)).div hden
        (mul_ne_zero hQinf_ne haQinf_ne)).congr' (hev.mono fun _ h ↦ h.symm)
    · dsimp only [F_R]
      split_ifs with h
      · have hrew : c r * α r / (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) =
            ((qPochhammer q q (N - r))⁻¹ * (qPochhammer (a * q) q (N + r))⁻¹) * (c r * α r) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew, norm_mul, norm_mul]
        have h12 : ‖(qPochhammer q q (N - r))⁻¹‖ * ‖(qPochhammer (a * q) q (N + r))⁻¹‖ ≤
            MQ * MaQ := mul_le_mul (hMQ (N - r)) (hMaQ (N + r)) (norm_nonneg _) hMQ_pos.le
        exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg hMQ_pos.le hMaQ_pos.le) (norm_nonneg _)
  have heq : ∀ N : ℕ, ∑' j : ℕ, F_L N j = ∑' r : ℕ, F_R N r := by
    intro N
    rw [hFL_sum, hFR_sum]
    have := hbpN N
    simp only at this
    rw [this]
  have hlim := tendsto_nhds_unique htend_L (htend_R.congr (fun N ↦ (heq N).symm))
  -- extract the identity
  have hL : ∑' j : ℕ, (c j / qPochhammerInf q q) * β j =
      (qPochhammerInf q q)⁻¹ * ∑' j : ℕ, c j * β j := by
    rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
  have hR : ∑' r : ℕ, c r * α r / (qPochhammerInf q q * qPochhammerInf (a * q) q) =
      (qPochhammerInf q q)⁻¹ * ((qPochhammerInf (a * q) q)⁻¹ * ∑' r : ℕ, c r * α r) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun r ↦ by field_simp
  rw [hL, hR] at hlim
  have hfin := mul_left_cancel₀ (inv_ne_zero hQinf_ne) hlim
  convert hsβ.of_norm.hasSum using 1
  rw [hfin, one_div]

/-! ### Row 3.2.7: A two-sided Bailey pair relative to `a = 1` (`p2:lem:bpz`) -/

private lemma choose_two_add (r : ℕ) : r * (r + 1) / 2 = r.choose 2 + r := by
  have h1 : (r + 1).choose 2 = r.choose 2 + r := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  rw [← h1, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- `(x;q)_r (1 - x qʳ) = (1 - x)(xq;q)_r`. -/
private lemma qPoch_shift (x q : ℂ) (r : ℕ) :
    qPochhammer x q r * (1 - x * q ^ r) = (1 - x) * qPochhammer (x * q) q r := by
  rw [← MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_left]

/-- **Lemma 3.2.7** (`p2:lem:bpz`). For `0 < |q| < 1`, `z ∈ ℂ^×`, `z ∉ q^ℤ`,
`α₀ = 1`, `α_r = (-1)^r q^{r(r+1)/2} (1-z)(1-z⁻¹)(1+q^r) / ((1-zq^r)(1-z⁻¹q^r))` (`r ≥ 1`),
`β_n = 1/((qz;q)_n (q/z;q)_n)` form a Bailey pair relative to `a = 1`. -/
theorem baileyPair_watson {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ n : ℤ, z ≠ q ^ n) :
    BaileyPair 1 q
      (fun r : ℕ ↦ if r = 0 then 1 else
        (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) * ((1 - z) * (1 - z⁻¹) * (1 + q ^ r)) /
          ((1 - z * q ^ r) * (1 - z⁻¹ * q ^ r)))
      (fun n : ℕ ↦ 1 / (qPochhammer (q * z) q n * qPochhammer (q / z) q n)) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have hqk : ∀ k : ℕ, q ^ (k + 1) ≠ 1 := fun k h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact absurd this (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)).ne
  -- `1 - z qᵏ ≠ 0`, `1 - z⁻¹ qᵏ ≠ 0` for `k ≥ 1`
  have hzq : ∀ k : ℕ, 1 - z * q ^ (k + 1) ≠ 0 := fun k h ↦ by
    apply hz (-((k + 1 : ℕ) : ℤ))
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  have hziq : ∀ k : ℕ, 1 - z⁻¹ * q ^ (k + 1) ≠ 0 := fun k h ↦ by
    apply hz ((k + 1 : ℕ) : ℤ)
    rw [zpow_natCast]
    field_simp at h
    linear_combination h
  have hqz : ∀ n : ℕ, qPochhammer (q * z) q n ≠ 0 := fun n ↦
    MockTheta.BaileyChain.qPochhammer_ne_zero fun k _ h ↦ hzq k (by rw [pow_succ']; linear_combination -h)
  have hqiz : ∀ n : ℕ, qPochhammer (q / z) q n ≠ 0 := fun n ↦
    MockTheta.BaileyChain.qPochhammer_ne_zero fun k _ h ↦ hziq k (by
      rw [pow_succ']; rw [div_eq_inv_mul] at h; linear_combination -h)
  have hbp := MockTheta.BaileyChain.baileyLemma (a := 1) (ρ := z) (σ := z⁻¹) hq hq1 one_ne_zero
    (fun k ↦ by rw [one_mul]; exact hqk k) hz0 (inv_ne_zero hz0)
    (fun n ↦ by rw [one_mul]; exact hqiz n)
    (fun n ↦ by rw [one_mul, div_inv_eq_mul]; exact hqz n)
    (MockTheta.BaileyChain.unitBaileyPair hq hq1 one_ne_zero (fun k ↦ by rw [one_mul]; exact hqk k))
  convert hbp using 1
  · funext r
    simp only [MockTheta.BaileyChain.baileyAlpha', MockTheta.BaileyChain.qPochhammerList, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul, div_inv_eq_mul,
      mul_inv_cancel₀ hz0, div_one]
    rcases r with _ | m
    · simp [MockTheta.BaileyChain.unitAlpha, MockTheta.BaileyChain.qPochhammer_zero]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, MockTheta.BaileyChain.unitAlpha, one_mul]
      have e1 := qPoch_shift z q (m + 1)
      have e2 := qPoch_shift z⁻¹ q (m + 1)
      have e3 := MockTheta.BaileyChain.qPochhammer_succ_right q q m
      have hqm : qPochhammer q q m ≠ 0 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq1 m
      have h1q : 1 - q * q ^ m ≠ 0 := by rw [← pow_succ']; exact sub_ne_zero.2 (hqk m).symm
      have hA := hqz (m + 1)
      have hB := hqiz (m + 1)
      rw [mul_comm z q] at e1
      rw [mul_comm z⁻¹ q, ← div_eq_mul_inv] at e2
      rw [show q * z = z * q by ring] at hA ⊢
      have hzm := hzq m
      have hzim := hziq m
      rw [choose_two_add, pow_add, e3]
      have hz1 : qPochhammer z q (m + 1) = (1 - z) * qPochhammer (z * q) q (m + 1) /
          (1 - z * q ^ (m + 1)) := by
        rw [eq_div_iff hzm, mul_comm z q]; exact e1
      have hz2 : qPochhammer z⁻¹ q (m + 1) = (1 - z⁻¹) * qPochhammer (q / z) q (m + 1) /
          (1 - z⁻¹ * q ^ (m + 1)) := by
        rw [eq_div_iff hzim]; exact e2
      rw [hz1, hz2]
      rw [show 1 - q ^ (2 * (m + 1)) = (1 - q * q ^ m) * (1 + q ^ (m + 1)) by
        rw [← pow_succ']; ring]
      field_simp
      ring
  · funext n
    simp only [MockTheta.BaileyChain.baileyBeta', MockTheta.BaileyChain.qPochhammerList, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul, div_inv_eq_mul,
      mul_inv_cancel₀ hz0, div_one]
    rw [Finset.sum_eq_single 0]
    · simp only [MockTheta.BaileyChain.unitBeta, MockTheta.BaileyChain.qPochhammer_zero, Nat.sub_zero,
        pow_zero, mul_one, one_mul]
      have := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq1 n
      rw [show q * z = z * q by ring] at *
      field_simp
    · intro j _ hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp [MockTheta.BaileyChain.unitBeta]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

/-! ### Row 3.2.5: Watson's master relation (`p2:thm:master`) -/

/-- **Theorem 3.2.5** (`p2:thm:master`). For `0 < |q| < 1` and `z ∈ ℂ^×`, `z ∉ q^ℤ`:
`(q;q)_∞ ∑_{n≥0} q^{n²}/((qz;q)_n (q/z;q)_n)
  = ½ (1-z)(1-z⁻¹) ∑_{n ∈ ℤ} (-1)^n q^{n(3n+1)/2} (1+q^n) / ((1-zq^n)(1-z⁻¹q^n))`,
both series converging absolutely. -/
theorem watson_master {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ n : ℤ, z ≠ q ^ n) :
    Summable (fun n : ℕ ↦
      ‖q ^ (n ^ 2) / (qPochhammer (q * z) q n * qPochhammer (q / z) q n)‖) ∧
    Summable (fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
        ((1 - z * q ^ n) * (1 - z⁻¹ * q ^ n))‖) ∧
    qPochhammerInf q q *
        ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (q * z) q n * qPochhammer (q / z) q n) =
      1 / 2 * (1 - z) * (1 - z⁻¹) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
          ((1 - z * q ^ n) * (1 - z⁻¹ * q ^ n)) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have hqk : ∀ k : ℕ, q ^ (k + 1) ≠ 1 := fun k h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact absurd this (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)).ne
  have hd1 : ∀ n : ℤ, 1 - z * q ^ n ≠ 0 := fun n h ↦ by
    apply hz (-n)
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  have hd2 : ∀ n : ℤ, 1 - z⁻¹ * q ^ n ≠ 0 := fun n h ↦ by
    apply hz n
    field_simp at h
    linear_combination h
  have hK : (1 - z) * (1 - z⁻¹) ≠ 0 :=
    mul_ne_zero (by simpa using hd1 0) (by simpa using hd2 0)
  set K := (1 - z) * (1 - z⁻¹) with hKdef
  set α : ℕ → ℂ := fun r ↦ if r = 0 then 1 else
    (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) * ((1 - z) * (1 - z⁻¹) * (1 + q ^ r)) /
      ((1 - z * q ^ r) * (1 - z⁻¹ * q ^ r)) with hαdef
  set β : ℕ → ℂ := fun n ↦ 1 / (qPochhammer (q * z) q n * qPochhammer (q / z) q n) with hβdef
  have hbp : BaileyPair 1 q α β := baileyPair_watson hq0 hq1 hz0 hz
  -- boundedness of `β`
  have hqz : ∀ k : ℕ, (q * z) * q ^ k ≠ 1 := fun k h ↦ hd1 ((k + 1 : ℕ) : ℤ) (by
    rw [zpow_natCast, pow_succ']; linear_combination -h)
  have hqiz : ∀ k : ℕ, (q / z) * q ^ k ≠ 1 := fun k h ↦ hd2 ((k + 1 : ℕ) : ℤ) (by
    rw [zpow_natCast, pow_succ']; rw [div_eq_inv_mul] at h; linear_combination -h)
  obtain ⟨M1, hM1p, hM1⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 hqz
  obtain ⟨M2, hM2p, hM2⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 hqiz
  have hβb : ∀ n, ‖β n‖ ≤ M1 * M2 := fun n ↦ by
    simp only [hβdef, one_div, mul_inv, norm_mul]
    exact mul_le_mul (hM1 n) (hM2 n) (norm_nonneg _) hM1p.le
  -- boundedness of `α`
  set g : ℕ → ℂ := fun r ↦ K * (1 + q ^ r) / ((1 - z * q ^ r) * (1 - z⁻¹ * q ^ r)) with hgdef
  have hqr : Filter.Tendsto (fun r : ℕ ↦ q ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1
  have hg : Filter.Tendsto g Filter.atTop (nhds (K * (1 + 0) / ((1 - z * 0) * (1 - z⁻¹ * 0)))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add hqr)).div
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hqr)).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hqr))) (by simp))
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 (Metric.isBounded_range_of_tendsto g hg)
  have hαb : ∀ r, ‖α r‖ ≤ max 1 C := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [hαdef]
    · have hαr : α r = (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) * g r := by
        simp only [hαdef, hr, ↓reduceIte, hgdef, hKdef]; ring
      rw [hαr, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      have h1 : ‖q‖ ^ (r * (r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq1.le
      have h2 : ‖g r‖ ≤ C := hC _ ⟨r, rfl⟩
      calc ‖q‖ ^ (r * (r + 1) / 2) * ‖g r‖ ≤ 1 * C :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ ≤ max 1 C := by rw [one_mul]; exact le_max_right _ _
  have hlim := bailey_sum_limit (a := 1) hq1 (fun m ↦ by rw [one_mul]; exact hqk m) hbp
    ⟨_, hαb⟩ ⟨_, hβb⟩
  simp only [one_pow, one_mul] at hlim
  obtain ⟨hsα, hsβ⟩ := hlim
  have hsβn := summable_pow_sq_mul (a := 1) hq1 ⟨_, hβb⟩
  simp only [one_pow, one_mul] at hsβn
  have hsαn := summable_pow_sq_mul (a := 1) hq1 ⟨_, hαb⟩
  simp only [one_pow, one_mul] at hsαn
  -- the bilateral summand `T`
  set T : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
    ((1 - z * q ^ n) * (1 - z⁻¹ * q ^ n)) with hTdef
  have hexpN : ∀ n : ℕ, ((n : ℤ) * (3 * n + 1) / 2) = ((n ^ 2 + n * (n + 1) / 2 : ℕ) : ℤ) := by
    intro n
    have h2 : n ^ 2 + n * (n + 1) / 2 = n * (3 * n + 1) / 2 := by
      rw [show n * (3 * n + 1) = n * (n + 1) + n ^ 2 * 2 by ring, Nat.add_mul_div_right _ _ two_pos,
        add_comm]
    rw [h2, Int.natCast_div]; push_cast; ring_nf
  have hT0 : K * T 0 = 2 := by
    have : T 0 = 2 / K := by
      show (-1 : ℂ) ^ (0 : ℤ) * q ^ ((0 : ℤ) * (3 * 0 + 1) / 2) * (1 + q ^ (0 : ℤ)) /
        ((1 - z * q ^ (0 : ℤ)) * (1 - z⁻¹ * q ^ (0 : ℤ))) = 2 / K
      simp only [zpow_zero, zero_mul, Int.zero_ediv, mul_one, one_mul, hKdef]
      norm_num
    rw [this, mul_div_cancel₀ _ hK]
  have hTα : ∀ n : ℕ, q ^ (n ^ 2) * α n = K * T n - if n = 0 then 1 else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [hαdef, ↓reduceIte, Nat.cast_zero, hT0]
      norm_num
    · simp only [hαdef, hn, ↓reduceIte, hTdef, sub_zero]
      rw [hexpN n, zpow_natCast, zpow_natCast, zpow_natCast, pow_add, hKdef]
      ring
  have hTsym : ∀ n : ℕ, T (-(n : ℤ)) = T n := by
    intro n
    simp only [hTdef]
    have hy : q ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ hq
    have he : (n : ℤ) * (3 * n + 1) / 2 = (-(n : ℤ)) * (3 * -(n : ℤ) + 1) / 2 + n := by
      rw [show (n : ℤ) * (3 * n + 1) = (-(n : ℤ)) * (3 * -(n : ℤ) + 1) + n * 2 by ring,
        Int.add_mul_ediv_right _ _ two_ne_zero]
    have a1 := hd1 n
    have a2 := hd2 n
    have a3 := hd1 (-n)
    have a4 := hd2 (-n)
    rw [he, zpow_add₀ hq, zpow_neg, zpow_neg]
    rw [zpow_neg] at a3 a4
    have hm : ((-1 : ℂ) ^ (n : ℤ))⁻¹ = (-1 : ℂ) ^ (n : ℤ) := by
      rw [zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [hm]
    generalize q ^ (n : ℤ) = y at *
    generalize q ^ ((-(n : ℤ)) * (3 * -(n : ℤ) + 1) / 2) = Q at *
    field_simp
    ring
  -- summability over `ℤ`
  have hsTn : Summable (fun n : ℕ ↦ ‖T n‖) := by
    refine Summable.of_norm_bounded_eventually (hsαn.div_const ‖K‖) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have := hTα n
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), sub_zero] at this
    refine le_of_eq ?_
    rw [norm_norm, this, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hK)]
  have hsT : Summable (fun n : ℤ ↦ ‖T n‖) :=
    Summable.of_nat_of_neg hsTn (by simpa only [hTsym] using hsTn)
  refine ⟨?_, hsT, ?_⟩
  · simpa only [hβdef, mul_one_div] using hsβn
  -- the identity
  have hβeq : ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (q * z) q n * qPochhammer (q / z) q n) =
      ∑' n : ℕ, q ^ (n ^ 2) * β n := tsum_congr fun n ↦ by simp only [hβdef, mul_one_div]
  rw [hβeq, hsβ.tsum_eq, ← mul_assoc, mul_one_div_cancel
    (MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1), one_mul]
  have hα1 : ∑' n : ℕ, q ^ (n ^ 2) * α n = K * ∑' n : ℕ, T n - 1 := by
    rw [tsum_congr hTα, Summable.tsum_sub (hsTn.of_norm.mul_left K), tsum_mul_left]
    · rw [tsum_ite_eq]
    · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn]
  have hpair := hsT.of_norm.hasSum.nat_add_neg
  have h2T : ∑' n : ℕ, T n = (∑' n : ℤ, T n + T 0) / 2 := by
    rw [← hpair.tsum_eq]
    rw [show (fun n : ℕ ↦ T n + T (-(n : ℤ))) = fun n : ℕ ↦ 2 * T n from
      funext fun n ↦ by rw [hTsym]; ring, tsum_mul_left]
    ring
  rw [hα1, h2T]
  have : K * ((∑' n : ℤ, T n + T 0) / 2) - 1 = 1 / 2 * K * ∑' n : ℤ, T n := by
    rw [mul_div_assoc', mul_add, hT0]; ring
  rw [this, hKdef]
  ring

/-! ### Row 3.2.1: Appell–Lerch form of `f` (`p2:prop:f-appell`) -/

/-- **Proposition 3.2.1** (`p2:prop:f-appell`). For `0 < |q| < 1`,
`f(q) = (2/(q)_∞) ∑_{n ∈ ℤ} (-1)^n q^{n(3n+1)/2} / (1 + q^n)`, the series converging absolutely. -/
theorem f_eq_appellLerch {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ ‖appellATerm q n‖) ∧
      thirdOrder .f q = 2 / qPochhammerInf q q * ∑' n : ℤ, appellATerm q n := by
  refine ⟨(appellForms_linked hq0 hq1).1, ?_⟩
  -- `qⁿ ≠ -1`, i.e. `1 + qⁿ ≠ 0`, for every `n : ℤ`
  have hpow : ∀ n : ℤ, q ^ n ≠ -1 := by
    intro n h
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num at h
    · have h1 : ‖q‖ ^ n = 1 := by rw [← norm_zpow, h]; simp
      rcases lt_or_gt_of_ne hn with hn | hn
      · have := one_lt_zpow_of_neg₀ hq0 hq1 hn; linarith
      · have := zpow_lt_one₀ hq0 hq1 hn; linarith
  have hden : ∀ n : ℤ, 1 + q ^ n ≠ 0 := fun n h ↦ hpow n (by linear_combination h)
  obtain ⟨-, -, hW⟩ := watson_master (z := -1) hq0 hq1 (by norm_num)
    (fun n h ↦ hpow n h.symm)
  have hL : ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (q * -1) q n * qPochhammer (q / -1) q n) =
      thirdOrder .f q := by
    rw [thirdOrder]
    exact tsum_congr fun n ↦ by
      simp only [thirdOrderTerm, mul_neg_one, div_neg, div_one, sq]
  have hR : ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
      ((1 - -1 * q ^ n) * (1 - (-1)⁻¹ * q ^ n)) = ∑' n : ℤ, appellATerm q n := by
    refine tsum_congr fun n ↦ ?_
    have := hden n
    simp only [appellATerm, inv_neg, inv_one]
    rw [show (1 : ℂ) - -1 * q ^ n = 1 + q ^ n by ring]
    generalize q ^ n = y at *
    generalize q ^ (n * (3 * n + 1) / 2) = E
    field_simp
  rw [hL, hR] at hW
  have hQ := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have h2 : (1 / 2 : ℂ) * (1 - -1) * (1 - (-1)⁻¹) = 2 := by norm_num
  rw [h2] at hW
  rw [div_mul_eq_mul_div, eq_div_iff hQ]
  linear_combination hW

/-! ### Row 3.2.12: A two-sided Bailey pair relative to `a = q` (`p2:lem:bpx`) -/

private lemma baileyPair_smul {a q c : ℂ} {α β : ℕ → ℂ} (h : BaileyPair a q α β) :
    BaileyPair a q (fun r ↦ c * α r) (fun n ↦ c * β n) := by
  intro n
  dsimp only
  rw [h n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Lemma 3.2.12** (`p2:lem:bpx`). For `0 < |q| < 1`, `x ∈ ℂ^×`, `x ∉ q^ℤ`,
`α_r = (-1)^r q^{r(r+1)/2} (1 - q^{2r+1}) / ((1-q)(1-xq^r)(1-q^{r+1}/x))`,
`β_n = 1/((x;q)_{n+1} (q/x;q)_{n+1})` form a Bailey pair relative to `a = q`. -/
theorem baileyPair_g3 {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ n : ℤ, x ≠ q ^ n) :
    BaileyPair q q
      (fun r : ℕ ↦ (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) * (1 - q ^ (2 * r + 1)) /
        ((1 - q) * (1 - x * q ^ r) * (1 - q ^ (r + 1) / x)))
      (fun n : ℕ ↦ 1 / (qPochhammer x q (n + 1) * qPochhammer (q / x) q (n + 1))) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have hqk : ∀ k : ℕ, q ^ (k + 1) ≠ 1 := fun k h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact absurd this (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)).ne
  -- `1 - x qᵏ ≠ 0` and `1 - qᵏ/x ≠ 0` for every `k : ℕ`
  have hxq : ∀ k : ℕ, 1 - x * q ^ k ≠ 0 := fun k h ↦ by
    apply hx (-(k : ℤ))
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  have hxiq : ∀ k : ℕ, 1 - q ^ k / x ≠ 0 := fun k h ↦ by
    apply hx (k : ℤ)
    rw [zpow_natCast]
    field_simp at h
    linear_combination h
  have hP1 : ∀ n : ℕ, qPochhammer x q n ≠ 0 := fun n ↦
    MockTheta.BaileyChain.qPochhammer_ne_zero fun k _ h ↦ hxq k (by linear_combination -h)
  have hP2 : ∀ n : ℕ, qPochhammer (q / x) q n ≠ 0 := fun n ↦
    MockTheta.BaileyChain.qPochhammer_ne_zero fun k _ h ↦ hxiq (k + 1) (by
      rw [pow_succ']; field_simp at h ⊢; linear_combination -h)
  have hP3 : ∀ n : ℕ, qPochhammer (x * q) q n ≠ 0 := fun n ↦
    MockTheta.BaileyChain.qPochhammer_ne_zero fun k _ h ↦ hxq (k + 1) (by
      rw [pow_succ']; linear_combination -h)
  have hP4 : ∀ n : ℕ, qPochhammer (q / x * q) q n ≠ 0 := fun n ↦
    MockTheta.BaileyChain.qPochhammer_ne_zero fun k _ h ↦ hxiq (k + 2) (by
      rw [pow_succ, pow_succ]; field_simp at h ⊢; linear_combination -h)
  have hqqk : ∀ k : ℕ, q * q ^ (k + 1) ≠ 1 := fun k ↦ by rw [← pow_succ']; exact hqk (k + 1)
  have hqx : q / x ≠ 0 := div_ne_zero hq hx0
  have hbp := MockTheta.BaileyChain.baileyLemma (a := q) (ρ := x) (σ := q / x) hq hq1 hq hqqk hx0 hqx
    (fun n ↦ by rw [show q * q / x = q / x * q by ring]; exact hP4 n)
    (fun n ↦ by rw [show q * q / (q / x) = x * q by field_simp]; exact hP3 n)
    (MockTheta.BaileyChain.unitBaileyPair hq hq1 hq hqqk)
  have h1x : 1 - x ≠ 0 := by simpa using hxq 0
  have h1qx : 1 - q / x ≠ 0 := by simpa using hxiq 1
  have hc := baileyPair_smul (c := ((1 - x) * (1 - q / x))⁻¹) hbp
  have hqq : q * q / (x * (q / x)) = q := by field_simp
  convert hc using 1
  · funext r
    simp only [MockTheta.BaileyChain.baileyAlpha', MockTheta.BaileyChain.qPochhammerList, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, hqq]
    rw [show q * q / x = q / x * q by ring, show q * q / (q / x) = x * q by field_simp]
    have e1 := qPoch_shift x q r
    have e2 := qPoch_shift (q / x) q r
    have hA := hP3 r
    have hB := hP4 r
    have hr1 := hxq r
    have hr2 := hxiq (r + 1)
    have hx1 : qPochhammer x q r = (1 - x) * qPochhammer (x * q) q r / (1 - x * q ^ r) := by
      rw [eq_div_iff hr1]; exact e1
    have hx2 : qPochhammer (q / x) q r = (1 - q / x) * qPochhammer (q / x * q) q r /
        (1 - q ^ (r + 1) / x) := by
      rw [eq_div_iff hr2, ← e2]; congr 1; rw [pow_succ']; ring
    rw [hx1, hx2]
    rcases r with _ | m
    · simp only [MockTheta.BaileyChain.unitAlpha, pow_zero, MockTheta.BaileyChain.qPochhammer_zero]
      norm_num
      have : (1 : ℂ) - q ≠ 0 := sub_ne_zero.2 (by simpa using (hqk 0).symm)
      field_simp
    · simp only [MockTheta.BaileyChain.unitAlpha]
      -- `(q²;q)_m / (q;q)_{m+1} = 1/(1-q)`
      have hqm : qPochhammer (q * q) q m * (1 - q) = qPochhammer q q (m + 1) := by
        rw [MockTheta.BaileyChain.qPochhammer_succ_left]; ring
      have hqm1 : qPochhammer q q (m + 1) ≠ 0 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq1 _
      have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.2 (by simpa using (hqk 0).symm)
      have hrat : qPochhammer (q * q) q m / qPochhammer q q (m + 1) = 1 / (1 - q) := by
        have hqq2 : qPochhammer (q * q) q m ≠ 0 := fun h0 ↦ hqm1 (by rw [← hqm, h0, zero_mul])
        rw [← hqm, div_mul_eq_div_div, div_self hqq2]
      rw [mul_div_assoc _ (qPochhammer (q * q) q m), hrat, choose_two_add, pow_add]
      rw [show q * q ^ (2 * (m + 1)) = q ^ (2 * (m + 1) + 1) by ring]
      generalize qPochhammer (x * q) q (m + 1) = A at hA ⊢
      generalize qPochhammer (q / x * q) q (m + 1) = B at hB ⊢
      have hr2' : x - q ^ (m + 1 + 1) ≠ 0 := by
        intro h0; apply hr2; field_simp; linear_combination h0
      have hqx' : x - q ≠ 0 := by
        intro h0; apply h1qx; field_simp; linear_combination h0
      field_simp
      ring
  · funext n
    simp only [MockTheta.BaileyChain.baileyBeta', MockTheta.BaileyChain.qPochhammerList, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, hqq]
    rw [Finset.sum_eq_single 0]
    · simp only [MockTheta.BaileyChain.unitBeta, MockTheta.BaileyChain.qPochhammer_zero, Nat.sub_zero,
        pow_zero, mul_one, one_mul]
      rw [show q * q / x = q / x * q by ring, show q * q / (q / x) = x * q by field_simp,
        MockTheta.BaileyChain.qPochhammer_succ_left x, MockTheta.BaileyChain.qPochhammer_succ_left (q / x)]
      have := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq1 n
      have := hP3 n
      have := hP4 n
      field_simp
    · intro j _ hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp [MockTheta.BaileyChain.unitBeta]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

/-! ### Row 3.2.13: Series form of the universal mock theta function (`p2:thm:g3hecke`) -/

/-- The `q`-hypergeometric series `𝗀₃(x; q) = ∑_{n≥0} q^{n(n+1)} / ((x;q)_{n+1} (q/x;q)_{n+1})`
(`p2:eq:g3series`). -/
noncomputable def g3Series (x q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1)) / (qPochhammer x q (n + 1) * qPochhammer (q / x) q (n + 1))

/-- **Theorem 3.2.13** (`p2:thm:g3hecke`). For `0 < |q| < 1`, `x ∈ ℂ^×`, `x ∉ q^ℤ`, the series
`𝗀₃(x; q)` converges absolutely and
`(q)_∞ ∑_{n≥0} q^{n(n+1)}/((x;q)_{n+1}(q/x;q)_{n+1}) = ∑_{n ∈ ℤ} (-1)^n q^{3n(n+1)/2}/(1 - xq^n)`;
equivalently `𝗀₃(x; q) = g₃(x; q)`. -/
theorem g3_series_eq_appellLerch {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ n : ℤ, x ≠ q ^ n) :
    Summable (fun n : ℕ ↦
      ‖q ^ (n * (n + 1)) / (qPochhammer x q (n + 1) * qPochhammer (q / x) q (n + 1))‖) ∧
    qPochhammerInf q q * g3Series x q = ∑' n : ℤ, g3Term x q n ∧
    g3Series x q = g3 x q := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have hqk : ∀ k : ℕ, q ^ (k + 1) ≠ 1 := fun k h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact absurd this (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)).ne
  have hd1 : ∀ n : ℤ, 1 - x * q ^ n ≠ 0 := fun n h ↦ by
    apply hx (-n)
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  have hd2 : ∀ n : ℤ, 1 - q ^ n / x ≠ 0 := fun n h ↦ by
    apply hx n
    field_simp at h
    linear_combination h
  have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.2 (by simpa using (hqk 0).symm)
  set α : ℕ → ℂ := fun r ↦ (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) * (1 - q ^ (2 * r + 1)) /
    ((1 - q) * (1 - x * q ^ r) * (1 - q ^ (r + 1) / x)) with hαdef
  set β : ℕ → ℂ := fun n ↦ 1 / (qPochhammer x q (n + 1) * qPochhammer (q / x) q (n + 1))
    with hβdef
  have hbp : BaileyPair q q α β := baileyPair_g3 hq0 hq1 hx0 hx
  -- boundedness of `β`
  have hx1 : ∀ k : ℕ, x * q ^ k ≠ 1 := fun k h ↦ hd1 (k : ℤ) (by
    rw [zpow_natCast]; linear_combination -h)
  have hx2 : ∀ k : ℕ, (q / x) * q ^ k ≠ 1 := fun k h ↦ hd2 ((k + 1 : ℕ) : ℤ) (by
    rw [zpow_natCast, pow_succ']; field_simp at h ⊢; linear_combination -h)
  obtain ⟨M1, hM1p, hM1⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 hx1
  obtain ⟨M2, hM2p, hM2⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 hx2
  have hβb : ∀ n, ‖β n‖ ≤ M1 * M2 := fun n ↦ by
    simp only [hβdef, one_div, mul_inv, norm_mul]
    exact mul_le_mul (hM1 _) (hM2 _) (norm_nonneg _) hM1p.le
  -- boundedness of `α`
  set g : ℕ → ℂ := fun r ↦ (1 - q * (q ^ r) ^ 2) /
    ((1 - q) * (1 - x * q ^ r) * (1 - q * q ^ r / x)) with hgdef
  have hqr : Filter.Tendsto (fun r : ℕ ↦ q ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1
  have hg : Filter.Tendsto g Filter.atTop
      (nhds ((1 - q * 0 ^ 2) / ((1 - q) * (1 - x * 0) * (1 - q * 0 / x)))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hqr.pow 2))).div
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hqr))).mul
        (tendsto_const_nhds.sub ((tendsto_const_nhds.mul hqr).div_const x)))
      (by simpa using h1q)
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 (Metric.isBounded_range_of_tendsto g hg)
  have hαb : ∀ r, ‖α r‖ ≤ C := fun r ↦ by
    have hαr : α r = (-1 : ℂ) ^ r * q ^ (r * (r + 1) / 2) * g r := by
      simp only [hαdef, hgdef]
      rw [show q ^ (2 * r + 1) = q * (q ^ r) ^ 2 by ring, show q ^ (r + 1) = q * q ^ r by ring]
      ring
    rw [hαr, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h1 : ‖q‖ ^ (r * (r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq1.le
    calc ‖q‖ ^ (r * (r + 1) / 2) * ‖g r‖ ≤ 1 * C :=
          mul_le_mul h1 (hC _ ⟨r, rfl⟩) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hqqk : ∀ m : ℕ, q * q ^ (m + 1) ≠ 1 := fun m ↦ by rw [← pow_succ']; exact hqk (m + 1)
  obtain ⟨-, hsβ⟩ := bailey_sum_limit (a := q) hq1 hqqk hbp ⟨_, hαb⟩ ⟨_, hβb⟩
  have hsβn := summable_pow_sq_mul (a := q) hq1 ⟨_, hβb⟩
  have hser : ∀ n : ℕ, q ^ (n * (n + 1)) / (qPochhammer x q (n + 1) *
      qPochhammer (q / x) q (n + 1)) = q ^ n * q ^ (n ^ 2) * β n := fun n ↦ by
    simp only [hβdef, ← pow_add]; rw [mul_one_div]; ring_nf
  have hsum1 : Summable (fun n : ℕ ↦
      ‖q ^ (n * (n + 1)) / (qPochhammer x q (n + 1) * qPochhammer (q / x) q (n + 1))‖) := by
    simpa only [hser] using hsβn
  have hQinf : qPochhammerInf q q = (1 - q) * qPochhammerInf (q * q) q :=
    MockTheta.BaileyChain.qPochhammerInf_shift q hq1
  have hQne : qPochhammerInf (q * q) q ≠ 0 := fun h ↦
    MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1 (by rw [hQinf, h, mul_zero])
  -- `(q)_∞ 𝗀₃ = (1 - q) ∑ q^{r² + r} α_r`
  have hmain : qPochhammerInf q q * g3Series x q =
      ∑' r : ℕ, (1 - q) * (q ^ r * q ^ (r ^ 2) * α r) := by
    rw [g3Series, tsum_congr hser, hsβ.tsum_eq, hQinf, tsum_mul_left, mul_assoc,
      ← mul_assoc (qPochhammerInf (q * q) q), mul_one_div_cancel hQne, one_mul]
  -- pair the terms `n` and `-(n+1)` of the bilateral sum
  have hsZ := (g3_summable hq0 hq1 hx0 hx).of_norm.hasSum.nat_add_neg_add_one
  have hterm : ∀ r : ℕ, (1 - q) * (q ^ r * q ^ (r ^ 2) * α r) =
      g3Term x q r + g3Term x q (-((r : ℤ) + 1)) := by
    intro r
    have e1 : (3 * (r : ℤ) * ((r : ℤ) + 1) / 2) = ((3 * r * (r + 1) / 2 : ℕ) : ℤ) := by
      rw [Int.natCast_div]; push_cast; ring_nf
    have e2 : (3 * (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) + 1) / 2) =
        ((3 * r * (r + 1) / 2 : ℕ) : ℤ) := by
      rw [← e1]; ring_nf
    have e3 : r + r ^ 2 + r * (r + 1) / 2 = 3 * r * (r + 1) / 2 := by
      rw [show 3 * r * (r + 1) = r * (r + 1) + (r + r ^ 2) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]; ring
    have hy : q ^ r ≠ 0 := pow_ne_zero _ hq
    have hp1 : q ^ (2 * r + 1) = q * (q ^ r) ^ 2 := by ring
    have hp2 : q ^ (r + 1) = q * q ^ r := by ring
    have hp3 : q ^ (3 * r * (r + 1) / 2) = q ^ r * q ^ (r ^ 2) * q ^ (r * (r + 1) / 2) := by
      rw [← e3, pow_add, pow_add]
    have a1 : 1 - x * q ^ r ≠ 0 := by have := hd1 r; rwa [zpow_natCast] at this
    have a2 : 1 - q * q ^ r / x ≠ 0 := by
      rw [← hp2]; have := hd2 ((r + 1 : ℕ) : ℤ); rwa [zpow_natCast] at this
    have a3 : 1 - x * (q ^ r * q)⁻¹ ≠ 0 := by
      have := hd1 (-((r : ℤ) + 1)); rwa [zpow_neg, zpow_add₀ hq, zpow_natCast, zpow_one] at this
    have hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.2 one_ne_zero
    simp only [g3Term, hαdef, e1, e2, zpow_natCast, zpow_neg, zpow_add₀ hq, zpow_add₀ hm1,
      zpow_one]
    rw [hp1, hp2, hp3]
    generalize q ^ r = y at *
    generalize q ^ (r ^ 2) = F at *
    generalize q ^ (r * (r + 1) / 2) = E at *
    have hs : ((-1 : ℂ) ^ r)⁻¹ = (-1) ^ r := by rw [← inv_pow, inv_neg, inv_one]
    rw [mul_inv, hs, inv_neg, inv_one]
    have hy0 : y ≠ 0 := hy
    have hq1x : x - q * y ≠ 0 := fun h0 ↦ a2 (by field_simp; linear_combination h0)
    have hqyx : q * y - x ≠ 0 := fun h0 ↦ hq1x (by linear_combination -h0)
    have hyq : y * q - x ≠ 0 := fun h0 ↦ hq1x (by linear_combination -h0)
    have a1' : 1 - y * x ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  refine ⟨hsum1, ?_, ?_⟩
  · rw [hmain, tsum_congr hterm, hsZ.tsum_eq]
  · have h2 : qPochhammerInf q q * g3Series x q = ∑' n : ℤ, g3Term x q n := by
      rw [hmain, tsum_congr hterm, hsZ.tsum_eq]
    rw [g3, ← h2, ← mul_assoc, one_div_mul_cancel (MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1),
      one_mul]

/-! ### Row 3.2.11: Universal mock theta form of `ω` and `f` (`p2:prop:g3`) -/

/-- **Proposition 3.2.11** (`p2:prop:g3`). For `0 < |q| < 1`,
`ω(q) = g₃(q; q²)` and `f(q) = 2 - 2 g₃(-1; q)`. -/
theorem g3_omega_f {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    thirdOrder .omega q = g3 q (q ^ 2) ∧ thirdOrder .f q = 2 - 2 * g3 (-1) q := by
  refine ⟨?_, (appell_AB_equiv hq0 hq1).1 (f_eq_appellLerch hq0 hq1).2⟩
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have hQ0 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; positivity
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hx : ∀ n : ℤ, q ≠ (q ^ 2) ^ n := by
    intro n h
    have hn := congrArg norm h
    rw [norm_zpow, norm_pow] at hn
    have h1 : ‖q‖ ^ (2 * n - 1) = 1 := by
      rw [zpow_sub₀ hq0.ne', zpow_one, zpow_mul, zpow_ofNat, ← hn, div_self hq0.ne']
    rcases lt_or_gt_of_ne (show 2 * n - 1 ≠ 0 by omega) with hn | hn
    · have := one_lt_zpow_of_neg₀ hq0 hq1 hn; linarith
    · have := zpow_lt_one₀ hq0 hq1 hn; linarith
  obtain ⟨-, -, h3⟩ := g3_series_eq_appellLerch hQ0 hQ1 hq hx
  rw [← h3, g3Series, thirdOrder]
  refine tsum_congr fun n ↦ ?_
  simp only [thirdOrderTerm]
  rw [show q ^ 2 / q = q by field_simp, ← pow_mul, sq (qPochhammer q (q ^ 2) (n + 1))]
  ring_nf

end MockTheta.ThirdOrder
