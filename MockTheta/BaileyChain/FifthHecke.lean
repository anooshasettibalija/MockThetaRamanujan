import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.FifthOrder
import MockTheta.BaileyChain.Bailey
import MockTheta.BaileyChain.FifthPairs

/-!
# Andrews' Hecke-type identities (A1)–(A4)

Chapter 8 of the TeX: Bailey Pairs, Bailey's Lemma and the Bailey Chain.
TeX sections: §8.11 Andrews' (A1)–(A4).

Proves the one-finite-parameter Bailey lemma `baileyLemma_rho` (`p7:prop:rhoform`), limit
identities for `F₀`, `F₁`, the `σ = -1` transform (`p7:prop:sigma-1`), the reduction of `(A1)`,
the Hecke evaluation of `A_n(a, 0, q)` (`p7:lem:heckeA`), and Andrews'
Hecke-type identities `(A1)`–`(A4)`, which give `FifthOrder`'s four Hecke-type forms of `ψ₀, ψ₁, φ₀, φ₁`.

## Main declarations
* `MockTheta.BaileyChain.baileyLemma_rho` — the one-finite-parameter Bailey lemma.
* `MockTheta.BaileyChain.Fifth.F0_hecke`, `F1_hecke` — limit identities for `F₀`, `F₁`.
* `MockTheta.BaileyChain.Fifth.sigma_minus_one` — the `σ = -1` transform.
* `MockTheta.BaileyChain.Fifth.A1_reduced`, `hecke_A_b0` — reduction of `(A1)` and the Hecke evaluation.
* `MockTheta.BaileyChain.Fifth.A1_A2`, `A3_A4` — Andrews' `(A1)`–`(A4)` (`p7:thm:a1a2`, `p7:thm:a3a4`).
* `MockTheta.FifthOrder.Fifth.hecke_psi0`, `hecke_psi1`, `hecke_phi0`, `hecke_phi1` — `FifthOrder`'s
  Hecke-type forms (`p7:thm:a1a4`, restating `p5:thm:hecke-psiphi`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.3.6`, `8.11.1`,
`8.11.2`, `8.11.4`, `8.11.5`, `8.11.6`, `8.11.7`, `8.11.8`, `8.11.9`.

The fifth order functions `F₀, F₁, ψ₀, ψ₁, φ₀, φ₁, χ₀, χ₁` are defined once in
`MockTheta/Kernel/FifthOrder.lean` (namespace `MockTheta.SeventeenFunctions.Fifth`) and imported here. The
`FifthOrder` theorems `hecke_psi0`, … are declared in this file because their proofs belong to this
chapter.
-/

namespace MockTheta.BaileyChain

/-! ### Row 8.11.8: One-finite-parameter Bailey transform (`p7:prop:rhoform`) -/

/-- Coefficient `c_n = (ρ; Q)_n (-1)^n Q^{C(n, 2)} (a Q / ρ)^n` in Proposition 8.11.8. -/
noncomputable def rhoCoeff (a Q ρ : ℂ) (n : ℕ) : ℂ :=
  qPochhammer ρ Q n * (-1 : ℂ) ^ n * Q ^ (n.choose 2) * (a * Q / ρ) ^ n

/-- Helper: `r^{C(n, 2)} * K^n` is summable for `0 ≤ r < 1` and `K ≥ 0`. -/
private theorem summable_gaussian_choose {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K) :
    Summable (fun n : ℕ ↦ r ^ (n.choose 2) * K ^ n) := by
  by_cases hr_eq : r = 0
  · subst hr_eq
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : 0 < n.choose 2 := by
      rw [Nat.choose_two_right]
      have h2 : 2 ≤ n * (n - 1) := by
        calc
          2 = 2 * 1 := by norm_num
          _ ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [zero_pow hpos.ne', zero_mul]
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have hinv_pos : (0 : ℝ) < (2 * (K + 1))⁻¹ := inv_pos.mpr (by linarith)
    have hsmall : ∀ᶠ m : ℕ in Filter.atTop, r ^ m < (2 * (K + 1))⁻¹ :=
      hlim.eventually (isOpen_Iio.mem_nhds hinv_pos)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hsmall
    have hge : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    rw [← summable_nat_add_iff (2 * M + 2)]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_nat_add_iff (2 * M + 2)).mpr hge)
    set m := n + (2 * M + 2)
    have hch : m * M ≤ m.choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 * (m * M) ≤ m * (m - 1) := by
        calc
          2 * (m * M) = m * (2 * M) := by ring
          _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have hrpow : r ^ (m.choose 2) ≤ (r ^ M) ^ m := by
      rw [← pow_mul, mul_comm M m]
      exact pow_le_pow_of_le_one hr0 hr1.le hch
    have hstep : r ^ M * K ≤ (2 : ℝ)⁻¹ := by
      have h1 : r ^ M ≤ (2 * (K + 1))⁻¹ := (hM M le_rfl).le
      calc
        r ^ M * K ≤ (2 * (K + 1))⁻¹ * (K + 1) := by gcongr; linarith
        _ = (2 : ℝ)⁻¹ := by
          have hne : K + 1 ≠ 0 := by linarith
          field_simp [hne]
    calc
      r ^ (m.choose 2) * K ^ m ≤ (r ^ M) ^ m * K ^ m := by gcongr
      _ = (r ^ M * K) ^ m := (mul_pow _ _ _).symm
      _ ≤ ((2 : ℝ)⁻¹) ^ m := by gcongr

/-- Helper: `qPochhammer (z⁻¹) Q j * z^j = ∏_{i < j} (z - Q^i)`. -/
private theorem qPochhammer_inv_mul_pow' (z Q : ℂ) (hz : z ≠ 0) (j : ℕ) :
    qPochhammer z⁻¹ Q j * z ^ j = ∏ i ∈ Finset.range j, (z - Q ^ i) := by
  unfold qPochhammer
  rw [show z ^ j = ∏ _i ∈ Finset.range j, z by rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [hz]

/-- Helper: `∏_{i < j} (0 - Q^i) = (-1)^j * Q^{C(j, 2)}`. -/
private theorem prod_zero_sub_pow (Q : ℂ) (j : ℕ) :
    ∏ i ∈ Finset.range j, ((0 : ℂ) - Q ^ i) = (-1 : ℂ) ^ j * Q ^ (j.choose 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hch, pow_succ, pow_add]
    ring

/-- Helper: if `(x; Q)_n ≠ 0` for all `n`, then `x * Q^k ≠ 1` for all `k`. -/
private theorem mul_pow_ne_one_of_qPochhammer_ne_zero {x Q : ℂ}
    (h : ∀ n : ℕ, qPochhammer x Q n ≠ 0) (k : ℕ) : x * Q ^ k ≠ 1 := by
  intro heq
  exact h (k + 1) ((qPochhammer_eq_zero_iff x Q (k + 1)).mpr ⟨k, Nat.lt_succ_self k, heq⟩)

/-- Helper: `rhoCoeff` times an exponentially bounded sequence is norm-summable. -/
private theorem summable_norm_rhoCoeff_mul {a Q ρ : ℂ} (hQ1 : ‖Q‖ < 1)
    {f : ℕ → ℂ} {C R : ℝ} (hf : ∀ n : ℕ, ‖f n‖ ≤ C * R ^ n) :
    Summable (fun n : ℕ ↦ ‖rhoCoeff a Q ρ n * f n‖) := by
  obtain ⟨Cρ, hCρ_pos, hCρ⟩ := qPochhammer_norm_bdd ρ hQ1
  have hdom : Summable (fun n : ℕ ↦ (Cρ * |C|) * (‖Q‖ ^ (n.choose 2) * (‖a * Q / ρ‖ * |R|) ^ n)) :=
    (summable_gaussian_choose (norm_nonneg Q) hQ1 (by positivity)).mul_left (Cρ * |C|)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have h1 : ‖rhoCoeff a Q ρ n‖ ≤ Cρ * ‖Q‖ ^ (n.choose 2) * ‖a * Q / ρ‖ ^ n := by
    simp only [rhoCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    gcongr
    exact hCρ n
  have h2 : ‖f n‖ ≤ |C| * |R| ^ n :=
    (hf n).trans (by rw [← abs_pow, ← abs_mul]; exact le_abs_self _)
  rw [norm_mul]
  calc
    ‖rhoCoeff a Q ρ n‖ * ‖f n‖
      ≤ (Cρ * ‖Q‖ ^ (n.choose 2) * ‖a * Q / ρ‖ ^ n) * (|C| * |R| ^ n) := by
        gcongr
    _ = (Cρ * |C|) * (‖Q‖ ^ (n.choose 2) * (‖a * Q / ρ‖ * |R|) ^ n) := by
        rw [mul_pow]; ring

/-- Helper: finite-sum Bailey identity for one finite parameter `ρ` and `σ → ∞`. -/
private theorem baileyLemma_rho_finite {a Q ρ : ℂ} (hQ0 : 0 < ‖Q‖) (hQ1 : ‖Q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * Q ^ (k + 1) ≠ 1) (hρ : ρ ≠ 0)
    (hdenρ : ∀ n : ℕ, qPochhammer (a * Q / ρ) Q n ≠ 0)
    {α β : ℕ → ℂ} (hbp : BaileyPairBase a Q α β) (N : ℕ) :
    (1 / qPochhammer (a * Q / ρ) Q N) *
        ∑ j ∈ Finset.range (N + 1), (rhoCoeff a Q ρ j / qPochhammer Q Q (N - j)) * β j =
      ∑ r ∈ Finset.range (N + 1),
        (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
          (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) := by
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQ0
  let u : ℕ → ℂ := fun m ↦ (((m : ℝ) + 2)⁻¹ : ℂ)
  have hu_ne : ∀ m : ℕ, u m ≠ 0 := by
    intro m
    simp only [u, ne_eq, inv_eq_zero]
    exact_mod_cast (show (m : ℝ) + 2 ≠ 0 by positivity)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (0 : ℂ)) := by
    have hreal : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
    simpa only [u, Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_zero] using hcomp
  have hfin_prod : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (l : ℕ → ℂ),
      (∀ i ∈ s, Filter.Tendsto (fun m ↦ f i m) Filter.atTop (nhds (l i))) →
      Filter.Tendsto (fun m ↦ ∏ i ∈ s, f i m) Filter.atTop (nhds (∏ i ∈ s, l i)) := by
    intro s f l
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hs
      have h1 := hs k (Finset.mem_insert_self k s)
      have h2 := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.prod_insert hk] using h1.mul h2
  have hfin_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (l : ℕ → ℂ),
      (∀ i ∈ s, Filter.Tendsto (fun m ↦ f i m) Filter.atTop (nhds (l i))) →
      Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
    intro s f l
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hs
      have h1 := hs k (Finset.mem_insert_self k s)
      have h2 := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hk] using h1.add h2
  have hpoch_lim : ∀ (c : ℂ) (k : ℕ),
      Filter.Tendsto (fun m ↦ qPochhammer (c * u m) Q k) Filter.atTop (nhds 1) := by
    intro c k
    have h1 : Filter.Tendsto (fun m ↦ c * u m) Filter.atTop (nhds (c * 0)) :=
      tendsto_const_nhds.mul hu_lim
    rw [mul_zero] at h1
    simpa only [Function.comp_def, qPochhammer_zero_left] using
      ((continuous_qPochhammer Q k).tendsto 0).comp h1
  have hcoeff_lim : ∀ j : ℕ,
      Filter.Tendsto (fun m ↦ qPochhammer ρ Q j * (∏ i ∈ Finset.range j, (u m - Q ^ i)) *
        (a * Q / ρ) ^ j) Filter.atTop (nhds (rhoCoeff a Q ρ j)) := by
    intro j
    have hp : Filter.Tendsto (fun m ↦ ∏ i ∈ Finset.range j, (u m - Q ^ i)) Filter.atTop
        (nhds (∏ i ∈ Finset.range j, ((0 : ℂ) - Q ^ i))) :=
      hfin_prod _ _ _ fun i _ ↦ hu_lim.sub tendsto_const_nhds
    rw [prod_zero_sub_pow] at hp
    simpa only [rhoCoeff, mul_assoc] using (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
  have hnorm_small : ∀ᶠ m in Filter.atTop, ‖a * Q * u m‖ < 1 := by
    have h0 : Filter.Tendsto (fun m ↦ ‖a * Q * u m‖) Filter.atTop (nhds (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun m ↦ a * Q * u m) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hu_lim
      simpa only [norm_zero] using h1.norm
    exact h0.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Set.Iio 1 by norm_num))
  have hev_eq : ∀ᶠ m in Filter.atTop,
      baileyBeta' a Q ρ (u m)⁻¹ β N =
        ∑ r ∈ Finset.range (N + 1),
          baileyAlpha' a Q ρ (u m)⁻¹ α r /
            (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) := by
    filter_upwards [hnorm_small] with m hm
    have hinv_ne : (u m)⁻¹ ≠ 0 := inv_ne_zero (hu_ne m)
    have hdenσ : ∀ n : ℕ, qPochhammer (a * Q / (u m)⁻¹) Q n ≠ 0 := by
      intro n
      rw [div_inv_eq_mul]
      apply qPochhammer_ne_zero
      intro i _ h1
      have hlt : ‖a * Q * u m * Q ^ i‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc
          ‖a * Q * u m‖ * ‖Q‖ ^ i ≤ ‖a * Q * u m‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg Q) hQ1.le) (norm_nonneg _)
          _ < 1 := by linarith
      rw [h1, norm_one] at hlt
      exact lt_irrefl _ hlt
    exact baileyLemma hQne hQ1 ha0 ha hρ hinv_ne hdenρ hdenσ hbp N
  have hdiv_um : ∀ m : ℕ, a * Q / (ρ * (u m)⁻¹) = (a * Q / ρ) * u m := by
    intro m; field_simp [hρ, hu_ne m]
  have hL_rew : ∀ m : ℕ, baileyBeta' a Q ρ (u m)⁻¹ β N =
      (1 / (qPochhammer (a * Q / ρ) Q N * qPochhammer (a * Q * u m) Q N)) *
        ∑ j ∈ Finset.range (N + 1),
          ((qPochhammer ρ Q j * (∏ i ∈ Finset.range j, (u m - Q ^ i)) * (a * Q / ρ) ^ j) *
            qPochhammer ((a * Q / ρ) * u m) Q (N - j) / qPochhammer Q Q (N - j)) * β j := by
    intro m
    simp only [baileyBeta', qPochhammerList_cons, qPochhammerList_nil, mul_one,
      div_inv_eq_mul, hdiv_um m, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← qPochhammer_inv_mul_pow' (u m) Q (hu_ne m) j, mul_pow]
    ring
  have hR_rew : ∀ m r : ℕ, baileyAlpha' a Q ρ (u m)⁻¹ α r =
      ((qPochhammer ρ Q r * (∏ i ∈ Finset.range r, (u m - Q ^ i)) * (a * Q / ρ) ^ r) /
        (qPochhammer (a * Q / ρ) Q r * qPochhammer (a * Q * u m) Q r)) * α r := by
    intro m r
    simp only [baileyAlpha', qPochhammerList_cons, qPochhammerList_nil, mul_one,
      div_inv_eq_mul, hdiv_um m]
    rw [← qPochhammer_inv_mul_pow' (u m) Q (hu_ne m) r, mul_pow]
    ring
  have hlim_L : Filter.Tendsto (fun m ↦ baileyBeta' a Q ρ (u m)⁻¹ β N) Filter.atTop
      (nhds ((1 / qPochhammer (a * Q / ρ) Q N) *
        ∑ j ∈ Finset.range (N + 1), (rhoCoeff a Q ρ j / qPochhammer Q Q (N - j)) * β j)) := by
    simp_rw [hL_rew]
    have hpre : Filter.Tendsto
        (fun m ↦ 1 / (qPochhammer (a * Q / ρ) Q N * qPochhammer (a * Q * u m) Q N)) Filter.atTop
        (nhds (1 / qPochhammer (a * Q / ρ) Q N)) := by
      have hd : Filter.Tendsto
          (fun m ↦ qPochhammer (a * Q / ρ) Q N * qPochhammer (a * Q * u m) Q N) Filter.atTop
          (nhds (qPochhammer (a * Q / ρ) Q N * 1)) :=
        (tendsto_const_nhds (x := qPochhammer (a * Q / ρ) Q N)).mul (hpoch_lim (a * Q) N)
      rw [mul_one] at hd
      exact (tendsto_const_nhds (x := (1 : ℂ))).div hd (hdenρ N)
    refine hpre.mul (hfin_sum _ _ _ fun j _ ↦ ?_)
    have hnum : Filter.Tendsto
        (fun m ↦ (qPochhammer ρ Q j * (∏ i ∈ Finset.range j, (u m - Q ^ i)) * (a * Q / ρ) ^ j) *
          qPochhammer ((a * Q / ρ) * u m) Q (N - j)) Filter.atTop
        (nhds (rhoCoeff a Q ρ j * 1)) :=
      (hcoeff_lim j).mul (hpoch_lim (a * Q / ρ) (N - j))
    rw [mul_one] at hnum
    exact (hnum.div_const (qPochhammer Q Q (N - j))).mul (tendsto_const_nhds (x := β j))
  have hlim_R : Filter.Tendsto
      (fun m ↦ ∑ r ∈ Finset.range (N + 1),
        baileyAlpha' a Q ρ (u m)⁻¹ α r /
          (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r))) Filter.atTop
      (nhds (∑ r ∈ Finset.range (N + 1),
        (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
          (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)))) := by
    refine hfin_sum _ _ _ fun r _ ↦ ?_
    simp_rw [hR_rew]
    have hd : Filter.Tendsto
        (fun m ↦ qPochhammer (a * Q / ρ) Q r * qPochhammer (a * Q * u m) Q r) Filter.atTop
        (nhds (qPochhammer (a * Q / ρ) Q r * 1)) :=
      (tendsto_const_nhds (x := qPochhammer (a * Q / ρ) Q r)).mul (hpoch_lim (a * Q) r)
    rw [mul_one] at hd
    have hα : Filter.Tendsto
        (fun m ↦ ((qPochhammer ρ Q r * (∏ i ∈ Finset.range r, (u m - Q ^ i)) * (a * Q / ρ) ^ r) /
          (qPochhammer (a * Q / ρ) Q r * qPochhammer (a * Q * u m) Q r)) * α r) Filter.atTop
        (nhds ((rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r)) :=
      ((hcoeff_lim r).div hd (hdenρ r)).mul (tendsto_const_nhds (x := α r))
    exact hα.div_const _
  exact tendsto_nhds_unique hlim_L (hlim_R.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- **Proposition 8.11.8** (`p7:prop:rhoform`). One-finite-parameter Bailey transform
(`σ → ∞` with `ρ` finite) in base `Q` (`0 < ‖Q‖ < 1`). -/
theorem baileyLemma_rho {a Q ρ : ℂ} (hQ0 : 0 < ‖Q‖) (hQ1 : ‖Q‖ < 1)
    (ha : ∀ k : ℕ, a * Q ^ (k + 1) ≠ 1) (hρ : ρ ≠ 0)
    (hdenρ : ∀ n : ℕ, qPochhammer (a * Q / ρ) Q n ≠ 0)
    {α β : ℕ → ℂ} (hbp : BaileyPairBase a Q α β)
    (hgrowth : ∃ C R : ℝ, ∀ n : ℕ, ‖α n‖ ≤ C * R ^ n ∧ ‖β n‖ ≤ C * R ^ n) :
    ∑' n : ℕ, rhoCoeff a Q ρ n * β n =
      (qPochhammerInf (a * Q / ρ) Q / qPochhammerInf (a * Q) Q) *
        ∑' n : ℕ, (rhoCoeff a Q ρ n / qPochhammer (a * Q / ρ) Q n) * α n := by
  by_cases ha0 : a = 0
  · subst ha0
    have hrho0 : ∀ n : ℕ, n ≠ 0 → rhoCoeff 0 Q ρ n = 0 := by
      intro n hn
      simp [rhoCoeff, zero_pow hn]
    rw [tsum_eq_single 0 (fun n hn ↦ by rw [hrho0 n hn, zero_mul]),
      tsum_eq_single 0 (fun n hn ↦ by rw [hrho0 n hn, zero_div, zero_mul])]
    have h0 := hbp 0
    simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      qPochhammer_zero, add_zero, mul_one, div_one] at h0
    simp [rhoCoeff, qPochhammerInf_zero_left, h0]
  · obtain ⟨C, R, hCR⟩ := hgrowth
    have ha' : ∀ k : ℕ, (a * Q) * Q ^ k ≠ 1 := by
      intro k; rw [mul_assoc, ← pow_succ']; exact ha k
    have haρ' : ∀ k : ℕ, (a * Q / ρ) * Q ^ k ≠ 1 :=
      mul_pow_ne_one_of_qPochhammer_ne_zero hdenρ
    have hQinf_ne : qPochhammerInf Q Q ≠ 0 := qPochhammerInf_self_ne_zero hQ1
    have haQinf_ne : qPochhammerInf (a * Q) Q ≠ 0 := qPochhammerInf_ne_zero hQ1 ha'
    have haQρinf_ne : qPochhammerInf (a * Q / ρ) Q ≠ 0 := qPochhammerInf_ne_zero hQ1 haρ'
    obtain ⟨MQ, hMQ_pos, hMQ⟩ := qPochhammer_self_inv_norm_bdd hQ1
    obtain ⟨MaQ, hMaQ_pos, hMaQ⟩ := qPochhammer_inv_norm_bdd hQ1 ha'
    obtain ⟨MaQρ, hMaQρ_pos, hMaQρ⟩ := qPochhammer_inv_norm_bdd hQ1 haρ'
    have hsumβ : Summable (fun n : ℕ ↦ ‖rhoCoeff a Q ρ n * β n‖) :=
      summable_norm_rhoCoeff_mul hQ1 (fun n ↦ (hCR n).2)
    have hsumα : Summable (fun n : ℕ ↦ ‖rhoCoeff a Q ρ n * α n‖) :=
      summable_norm_rhoCoeff_mul hQ1 (fun n ↦ (hCR n).1)
    -- Pass to N → ∞ on both sides of `baileyLemma_rho_finite`
    let F_L : ℕ → ℕ → ℂ := fun N j ↦
      if j ≤ N then (rhoCoeff a Q ρ j / qPochhammer Q Q (N - j)) * β j else 0
    let F_R : ℕ → ℕ → ℂ := fun N r ↦
      if r ≤ N then (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
        (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) else 0
    have hFL_sum : ∀ N : ℕ, ∑' j : ℕ, F_L N j =
        ∑ j ∈ Finset.range (N + 1), (rhoCoeff a Q ρ j / qPochhammer Q Q (N - j)) * β j := by
      intro N
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · apply Finset.sum_congr rfl
        intro j hj
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [F_L, hjN, ↓reduceIte]
      · intro j hj
        simp only [Finset.mem_range, not_lt] at hj
        have hnot : ¬ j ≤ N := by omega
        simp only [F_L, hnot, ↓reduceIte]
    have hFR_sum : ∀ N : ℕ, ∑' r : ℕ, F_R N r =
        ∑ r ∈ Finset.range (N + 1),
          (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
            (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) := by
      intro N
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · apply Finset.sum_congr rfl
        intro r hr
        have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp only [F_R, hrN, ↓reduceIte]
      · intro r hr
        simp only [Finset.mem_range, not_lt] at hr
        have hnot : ¬ r ≤ N := by omega
        simp only [F_R, hnot, ↓reduceIte]
    have htend_L : Filter.Tendsto (fun N ↦ ∑' j : ℕ, F_L N j) Filter.atTop
        (nhds (∑' j : ℕ, (rhoCoeff a Q ρ j / qPochhammerInf Q Q) * β j)) := by
      refine tendsto_tsum_of_dominated_convergence (hsumβ.mul_left MQ) (fun j ↦ ?_)
        (Filter.Eventually.of_forall fun N j ↦ ?_)
      · have hev : ∀ᶠ N in Filter.atTop,
            F_L N j = (rhoCoeff a Q ρ j / qPochhammer Q Q (N - j)) * β j := by
          filter_upwards [Filter.eventually_ge_atTop j] with N hN
          simp only [F_L, hN, ↓reduceIte]
        have hsub : Filter.Tendsto (fun N : ℕ ↦ N - j) Filter.atTop Filter.atTop :=
          Filter.tendsto_sub_atTop_nat j
        have hlim : Filter.Tendsto (fun N ↦ (rhoCoeff a Q ρ j / qPochhammer Q Q (N - j)) * β j)
            Filter.atTop (nhds ((rhoCoeff a Q ρ j / qPochhammerInf Q Q) * β j)) :=
          ((tendsto_const_nhds (x := rhoCoeff a Q ρ j)).div
            ((tendsto_qPochhammer_qPochhammerInf Q hQ1).comp hsub) hQinf_ne).mul
            (tendsto_const_nhds (x := β j))
        exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
      · dsimp only [F_L]
        split_ifs with h
        · rw [div_eq_mul_inv, mul_right_comm, norm_mul, mul_comm]
          gcongr
          exact hMQ (N - j)
        · rw [norm_zero]
          exact mul_nonneg hMQ_pos.le (norm_nonneg _)
    have htend_R : Filter.Tendsto (fun N ↦ ∑' r : ℕ, F_R N r) Filter.atTop
        (nhds (∑' r : ℕ,
          (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
            (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q))) := by
      refine tendsto_tsum_of_dominated_convergence (hsumα.mul_left (MQ * MaQ * MaQρ))
        (fun r ↦ ?_) (Filter.Eventually.of_forall fun N r ↦ ?_)
      · have hev : ∀ᶠ N in Filter.atTop,
            F_R N r = (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
              (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) := by
          filter_upwards [Filter.eventually_ge_atTop r] with N hN
          simp only [F_R, hN, ↓reduceIte]
        have hsub : Filter.Tendsto (fun N : ℕ ↦ N - r) Filter.atTop Filter.atTop :=
          Filter.tendsto_sub_atTop_nat r
        have hadd : Filter.Tendsto (fun N : ℕ ↦ N + r) Filter.atTop Filter.atTop :=
          Filter.tendsto_add_atTop_nat r
        have hden : Filter.Tendsto
            (fun N ↦ qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) Filter.atTop
            (nhds (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q)) :=
          ((tendsto_qPochhammer_qPochhammerInf Q hQ1).comp hsub).mul
            ((tendsto_qPochhammer_qPochhammerInf (a * Q) hQ1).comp hadd)
        have hlim :=
          (tendsto_const_nhds
            (x := (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r)).div
            hden (mul_ne_zero hQinf_ne haQinf_ne)
        exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
      · dsimp only [F_R]
        split_ifs with h
        · have hrew : (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
              (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) =
              ((qPochhammer Q Q (N - r))⁻¹ * (qPochhammer (a * Q) Q (N + r))⁻¹ *
                (qPochhammer (a * Q / ρ) Q r)⁻¹) * (rhoCoeff a Q ρ r * α r) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
          rw [hrew, norm_mul, norm_mul, norm_mul]
          have h1 : ‖(qPochhammer Q Q (N - r))⁻¹‖ ≤ MQ := hMQ (N - r)
          have h2 : ‖(qPochhammer (a * Q) Q (N + r))⁻¹‖ ≤ MaQ := hMaQ (N + r)
          have h3 : ‖(qPochhammer (a * Q / ρ) Q r)⁻¹‖ ≤ MaQρ := hMaQρ r
          have h12 : ‖(qPochhammer Q Q (N - r))⁻¹‖ * ‖(qPochhammer (a * Q) Q (N + r))⁻¹‖ ≤
              MQ * MaQ := mul_le_mul h1 h2 (norm_nonneg _) hMQ_pos.le
          have h123 : ‖(qPochhammer Q Q (N - r))⁻¹‖ * ‖(qPochhammer (a * Q) Q (N + r))⁻¹‖ *
              ‖(qPochhammer (a * Q / ρ) Q r)⁻¹‖ ≤ MQ * MaQ * MaQρ :=
            mul_le_mul h12 h3 (norm_nonneg _) (mul_nonneg hMQ_pos.le hMaQ_pos.le)
          exact mul_le_mul_of_nonneg_right h123 (norm_nonneg _)
        · rw [norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg hMQ_pos.le hMaQ_pos.le) hMaQρ_pos.le)
            (norm_nonneg _)
    have hpre_lim : Filter.Tendsto (fun N ↦ 1 / qPochhammer (a * Q / ρ) Q N) Filter.atTop
        (nhds (1 / qPochhammerInf (a * Q / ρ) Q)) :=
      (tendsto_const_nhds (x := (1 : ℂ))).div (tendsto_qPochhammer_qPochhammerInf (a * Q / ρ) hQ1)
        haQρinf_ne
    have hLHS_lim := hpre_lim.mul htend_L
    have heq_N : (fun N ↦ (1 / qPochhammer (a * Q / ρ) Q N) * ∑' j : ℕ, F_L N j) =
        (fun N ↦ ∑' r : ℕ, F_R N r) := by
      funext N
      rw [hFL_sum N, hFR_sum N]
      exact baileyLemma_rho_finite hQ0 hQ1 ha0 ha hρ hdenρ hbp N
    have heq_lim := tendsto_nhds_unique hLHS_lim (by rwa [← heq_N] at htend_R)
    have hpull_L : ∑' j : ℕ, (rhoCoeff a Q ρ j / qPochhammerInf Q Q) * β j =
        (1 / qPochhammerInf Q Q) * ∑' j : ℕ, rhoCoeff a Q ρ j * β j := by
      rw [← tsum_mul_left]
      congr 1; funext j; ring
    have hpull_R : ∑' r : ℕ,
        (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r /
          (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q) =
        (1 / (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q)) *
          ∑' r : ℕ, (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r := by
      rw [← tsum_mul_left]
      congr 1; funext r; ring
    rw [hpull_L, hpull_R] at heq_lim
    have hmul := congrArg (fun x ↦ (qPochhammerInf (a * Q / ρ) Q * qPochhammerInf Q Q) * x) heq_lim
    have hL_simp : qPochhammerInf (a * Q / ρ) Q * qPochhammerInf Q Q *
        (1 / qPochhammerInf (a * Q / ρ) Q *
          (1 / qPochhammerInf Q Q * ∑' j : ℕ, rhoCoeff a Q ρ j * β j)) =
        ∑' j : ℕ, rhoCoeff a Q ρ j * β j := by
      field_simp [haQρinf_ne, hQinf_ne]
    have hR_simp : qPochhammerInf (a * Q / ρ) Q * qPochhammerInf Q Q *
        (1 / (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q) *
          ∑' r : ℕ, (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r) =
        (qPochhammerInf (a * Q / ρ) Q / qPochhammerInf (a * Q) Q) *
          ∑' r : ℕ, (rhoCoeff a Q ρ r / qPochhammer (a * Q / ρ) Q r) * α r := by
      field_simp [haQρinf_ne, hQinf_ne, haQinf_ne]
    rw [hL_simp, hR_simp] at hmul
    exact hmul

namespace Fifth

open MockTheta.SeventeenFunctions.Fifth (F0 F1 psi0 psi1 phi0 phi1 chi0 chi1)

/-! ### Row 8.11.2: Limit identities for `F₀` and `F₁` (`p7:prop:a34`) -/

/-- Helper: `r^{n^2} * K^n` is summable for `0 ≤ r < 1` and `K ≥ 0`. -/
private theorem summable_gaussian_sq {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K) :
    Summable (fun n : ℕ ↦ r ^ (n ^ 2) * K ^ n) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_gaussian_choose hr0 hr1 hK)
  have hle : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hle) (pow_nonneg hK n)

/-- Helper: limiting Bailey lemma taken to `N → ∞`:
`(aQ; Q)_∞ ∑_{j ≥ 0} a^j Q^{j^2} β_j = ∑_{r ≥ 0} a^r Q^{r^2} α_r`. -/
private theorem baileyLemma_limit_tsum {a Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * Q ^ (k + 1) ≠ 1)
    {α β : ℕ → ℂ} (hbp : BaileyPair a Q α β)
    (hgrowth : ∃ C R : ℝ, ∀ n : ℕ, ‖α n‖ ≤ C * R ^ n ∧ ‖β n‖ ≤ C * R ^ n) :
    qPochhammerInf (a * Q) Q * (∑' j : ℕ, a ^ j * Q ^ (j ^ 2) * β j) =
      ∑' r : ℕ, a ^ r * Q ^ (r ^ 2) * α r := by
  obtain ⟨C, R, hCR⟩ := hgrowth
  have ha' : ∀ k : ℕ, (a * Q) * Q ^ k ≠ 1 := by
    intro k; rw [mul_assoc, ← pow_succ']; exact ha k
  have hQinf_ne : qPochhammerInf Q Q ≠ 0 := qPochhammerInf_self_ne_zero hQ1
  have haQinf_ne : qPochhammerInf (a * Q) Q ≠ 0 := qPochhammerInf_ne_zero hQ1 ha'
  obtain ⟨MQ, hMQ_pos, hMQ⟩ := qPochhammer_self_inv_norm_bdd hQ1
  obtain ⟨MaQ, hMaQ_pos, hMaQ⟩ := qPochhammer_inv_norm_bdd hQ1 ha'
  have hsum_dom : ∀ {f : ℕ → ℂ}, (∀ n : ℕ, ‖f n‖ ≤ C * R ^ n) →
      Summable (fun n : ℕ ↦ ‖a ^ n * Q ^ (n ^ 2) * f n‖) := by
    intro f hf
    have hbase : Summable (fun n : ℕ ↦ |C| * (‖Q‖ ^ (n ^ 2) * (‖a‖ * |R|) ^ n)) :=
      (summable_gaussian_sq (norm_nonneg Q) hQ1 (by positivity)).mul_left |C|
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase
    have hfn : ‖f n‖ ≤ |C| * |R| ^ n :=
      (hf n).trans (by rw [← abs_pow, ← abs_mul]; exact le_abs_self _)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_pow]
    calc
      ‖a‖ ^ n * ‖Q‖ ^ (n ^ 2) * ‖f n‖
        ≤ ‖a‖ ^ n * ‖Q‖ ^ (n ^ 2) * (|C| * |R| ^ n) := by gcongr
      _ = |C| * (‖Q‖ ^ (n ^ 2) * (‖a‖ ^ n * |R| ^ n)) := by ring
  have hsumβ := hsum_dom (fun n ↦ (hCR n).2)
  have hsumα := hsum_dom (fun n ↦ (hCR n).1)
  let F_L : ℕ → ℕ → ℂ := fun N j ↦
    if j ≤ N then (a ^ j * Q ^ (j ^ 2) / qPochhammer Q Q (N - j)) * β j else 0
  let F_R : ℕ → ℕ → ℂ := fun N r ↦
    if r ≤ N then a ^ r * Q ^ (r ^ 2) * α r /
      (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) else 0
  have hFL_sum : ∀ N : ℕ, ∑' j : ℕ, F_L N j =
      ∑ j ∈ Finset.range (N + 1), (a ^ j * Q ^ (j ^ 2) / qPochhammer Q Q (N - j)) * β j := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [F_L, hjN, ↓reduceIte]
    · intro j hj
      simp only [Finset.mem_range, not_lt] at hj
      have hnot : ¬ j ≤ N := by omega
      simp only [F_L, hnot, ↓reduceIte]
  have hFR_sum : ∀ N : ℕ, ∑' r : ℕ, F_R N r =
      ∑ r ∈ Finset.range (N + 1),
        a ^ r * Q ^ (r ^ 2) * α r /
          (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro r hr
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [F_R, hrN, ↓reduceIte]
    · intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      have hnot : ¬ r ≤ N := by omega
      simp only [F_R, hnot, ↓reduceIte]
  have htend_L : Filter.Tendsto (fun N ↦ ∑' j : ℕ, F_L N j) Filter.atTop
      (nhds (∑' j : ℕ, (a ^ j * Q ^ (j ^ 2) / qPochhammerInf Q Q) * β j)) := by
    refine tendsto_tsum_of_dominated_convergence (hsumβ.mul_left MQ) (fun j ↦ ?_)
      (Filter.Eventually.of_forall fun N j ↦ ?_)
    · have hev : ∀ᶠ N in Filter.atTop,
          F_L N j = (a ^ j * Q ^ (j ^ 2) / qPochhammer Q Q (N - j)) * β j := by
        filter_upwards [Filter.eventually_ge_atTop j] with N hN
        simp only [F_L, hN, ↓reduceIte]
      have hsub : Filter.Tendsto (fun N : ℕ ↦ N - j) Filter.atTop Filter.atTop :=
        Filter.tendsto_sub_atTop_nat j
      have hlim := ((tendsto_const_nhds (x := a ^ j * Q ^ (j ^ 2))).div
        ((tendsto_qPochhammer_qPochhammerInf Q hQ1).comp hsub) hQinf_ne).mul
        (tendsto_const_nhds (x := β j))
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    · dsimp only [F_L]
      split_ifs with h
      · rw [div_eq_mul_inv, mul_right_comm, norm_mul, mul_comm]
        gcongr
        exact hMQ (N - j)
      · rw [norm_zero]
        exact mul_nonneg hMQ_pos.le (norm_nonneg _)
  have htend_R : Filter.Tendsto (fun N ↦ ∑' r : ℕ, F_R N r) Filter.atTop
      (nhds (∑' r : ℕ, a ^ r * Q ^ (r ^ 2) * α r /
        (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q))) := by
    refine tendsto_tsum_of_dominated_convergence (hsumα.mul_left (MQ * MaQ))
      (fun r ↦ ?_) (Filter.Eventually.of_forall fun N r ↦ ?_)
    · have hev : ∀ᶠ N in Filter.atTop,
          F_R N r = a ^ r * Q ^ (r ^ 2) * α r /
            (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) := by
        filter_upwards [Filter.eventually_ge_atTop r] with N hN
        simp only [F_R, hN, ↓reduceIte]
      have hsub : Filter.Tendsto (fun N : ℕ ↦ N - r) Filter.atTop Filter.atTop :=
        Filter.tendsto_sub_atTop_nat r
      have hadd : Filter.Tendsto (fun N : ℕ ↦ N + r) Filter.atTop Filter.atTop :=
        Filter.tendsto_add_atTop_nat r
      have hden := ((tendsto_qPochhammer_qPochhammerInf Q hQ1).comp hsub).mul
        ((tendsto_qPochhammer_qPochhammerInf (a * Q) hQ1).comp hadd)
      have hlim := (tendsto_const_nhds (x := a ^ r * Q ^ (r ^ 2) * α r)).div
        hden (mul_ne_zero hQinf_ne haQinf_ne)
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    · dsimp only [F_R]
      split_ifs with h
      · have hrew : a ^ r * Q ^ (r ^ 2) * α r /
            (qPochhammer Q Q (N - r) * qPochhammer (a * Q) Q (N + r)) =
            ((qPochhammer Q Q (N - r))⁻¹ * (qPochhammer (a * Q) Q (N + r))⁻¹) *
              (a ^ r * Q ^ (r ^ 2) * α r) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew, norm_mul, norm_mul]
        have h12 : ‖(qPochhammer Q Q (N - r))⁻¹‖ * ‖(qPochhammer (a * Q) Q (N + r))⁻¹‖ ≤
            MQ * MaQ := mul_le_mul (hMQ (N - r)) (hMaQ (N + r)) (norm_nonneg _) hMQ_pos.le
        exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg hMQ_pos.le hMaQ_pos.le) (norm_nonneg _)
  have heq_N : (fun N ↦ ∑' j : ℕ, F_L N j) = (fun N ↦ ∑' r : ℕ, F_R N r) := by
    funext N
    rw [hFL_sum N, hFR_sum N]
    exact baileyLemma_limit hQ0 hQ1 ha0 ha hbp N
  have heq_lim := tendsto_nhds_unique htend_L (by rwa [← heq_N] at htend_R)
  have hpull_L : ∑' j : ℕ, (a ^ j * Q ^ (j ^ 2) / qPochhammerInf Q Q) * β j =
      (1 / qPochhammerInf Q Q) * ∑' j : ℕ, a ^ j * Q ^ (j ^ 2) * β j := by
    rw [← tsum_mul_left]; congr 1; funext j; ring
  have hpull_R : ∑' r : ℕ, a ^ r * Q ^ (r ^ 2) * α r /
      (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q) =
      (1 / (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q)) *
        ∑' r : ℕ, a ^ r * Q ^ (r ^ 2) * α r := by
    rw [← tsum_mul_left]; congr 1; funext r; ring
  rw [hpull_L, hpull_R] at heq_lim
  have hmul := congrArg (fun x ↦ (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q) * x) heq_lim
  have hL_simp : qPochhammerInf Q Q * qPochhammerInf (a * Q) Q *
      (1 / qPochhammerInf Q Q * ∑' j : ℕ, a ^ j * Q ^ (j ^ 2) * β j) =
      qPochhammerInf (a * Q) Q * ∑' j : ℕ, a ^ j * Q ^ (j ^ 2) * β j := by
    field_simp [hQinf_ne]
  have hR_simp : qPochhammerInf Q Q * qPochhammerInf (a * Q) Q *
      (1 / (qPochhammerInf Q Q * qPochhammerInf (a * Q) Q) *
        ∑' r : ℕ, a ^ r * Q ^ (r ^ 2) * α r) =
      ∑' r : ℕ, a ^ r * Q ^ (r ^ 2) * α r := by
    field_simp [hQinf_ne, haQinf_ne]
  rw [hL_simp, hR_simp] at hmul
  exact hmul

/-- Helper: `‖ePoly q r‖ ≤ 2 * r + 1` for `‖q‖ < 1`. -/
private theorem norm_ePoly_le {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    ‖ePoly q r‖ ≤ (2 * r + 1 : ℝ) := by
  rw [ePoly]
  refine (norm_sum_le _ _).trans ?_
  have h2 :
      ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        ‖q ^ ((2 * (r : ℤ) ^ 2 + r - 2 * j ^ 2 - j).toNat)‖ ≤
      ∑ _j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have h3 : ∑ _j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (1 : ℝ) = (2 * r + 1 : ℝ) := by
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
    rw [h]
    push_cast
    ring
  exact h2.trans_eq h3

/-- Helper: `(2 * r + 1 : ℝ) ≤ 3 * 2 ^ r` for all `r : ℕ`. -/
private theorem two_mul_add_one_le_three_mul_two_pow (r : ℕ) :
    (2 * r + 1 : ℝ) ≤ 3 * (2 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- **Proposition 8.11.2 (first identity)** (`p7:prop:a34`, eq. `p7:eq:F0hecke`).
`(q^2; q^2)_∞ F₀(q) = ∑_{r ≥ 0} q^{2r^2} α^{(F₀)}_r`. -/
theorem F0_hecke {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) * F0 q =
      ∑' r : ℕ, q ^ (2 * r ^ 2) * alpha_F0 q r := by
  by_cases hq0 : q = 0
  · subst hq0
    have hF0 : F0 0 = 1 := by
      unfold F0
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have hne : 2 * n ^ 2 ≠ 0 := by positivity
        simp [zero_pow hne]
    rw [hF0, zero_pow (by norm_num), qPochhammerInf_zero_left, mul_one]
    rw [tsum_eq_single 0]
    · simp [alpha_F0, ePoly]
    · intro r hr
      have hne : 2 * r ^ 2 ≠ 0 := by positivity
      simp [zero_pow hne]
  · have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have ha : ∀ k : ℕ, (1 : ℂ) * (q ^ 2) ^ (k + 1) ≠ 1 := by
      intro k h
      rw [one_mul] at h
      have h1 : ‖(q ^ 2) ^ (k + 1)‖ = 1 := by rw [h, norm_one]
      rw [norm_pow] at h1
      have hlt : ‖q ^ 2‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hQ1 (Nat.succ_ne_zero k)
      linarith
    have hodd : ∀ k : ℕ, q * (q ^ 2) ^ k ≠ 1 := by
      intro k h
      have h1 : ‖q * (q ^ 2) ^ k‖ = 1 := by rw [h, norm_one]
      rw [norm_mul, norm_pow, norm_pow] at h1
      have hlt : ‖q‖ * (‖q‖ ^ 2) ^ k < 1 := by
        calc
          ‖q‖ * (‖q‖ ^ 2) ^ k ≤ ‖q‖ * 1 := by
            gcongr
            exact pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg q])
          _ = ‖q‖ := mul_one _
          _ < 1 := hq
      linarith
    obtain ⟨Mβ, hMβ_pos, hMβ⟩ := qPochhammer_inv_norm_bdd hQ1 hodd
    have hgrowth : ∃ C R : ℝ, ∀ n : ℕ,
        ‖alpha_F0 q n‖ ≤ C * R ^ n ∧ ‖1 / qPochhammer q (q ^ 2) n‖ ≤ C * R ^ n := by
      refine ⟨max 6 Mβ, 2, fun n ↦ ⟨?_, ?_⟩⟩
      · have hle : ‖alpha_F0 q n‖ ≤ 6 * (2 : ℝ) ^ n := by
          cases n with
          | zero =>
            have h0 : ‖alpha_F0 q 0‖ ≤ (2 * (0 : ℕ) + 1 : ℝ) := by
              simpa [alpha_F0] using norm_ePoly_le hq 0
            norm_num at h0 ⊢
            linarith
          | succ m =>
            simp only [alpha_F0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            calc
              ‖q ^ ((m + 1) ^ 2 + (m + 1)) * ePoly q (m + 1) -
                  q ^ ((m + 1) ^ 2 + m) * ePoly q m‖
                ≤ ‖q ^ ((m + 1) ^ 2 + (m + 1)) * ePoly q (m + 1)‖ +
                    ‖q ^ ((m + 1) ^ 2 + m) * ePoly q m‖ := norm_sub_le _ _
              _ ≤ 1 * ‖ePoly q (m + 1)‖ + 1 * ‖ePoly q m‖ := by
                  rw [norm_mul, norm_mul, norm_pow, norm_pow]
                  gcongr
                  · exact pow_le_one₀ (norm_nonneg q) hq.le
                  · exact pow_le_one₀ (norm_nonneg q) hq.le
              _ ≤ (2 * (m + 1 : ℕ) + 1 : ℝ) + (2 * (m : ℕ) + 1 : ℝ) := by
                  rw [one_mul, one_mul]
                  exact add_le_add (norm_ePoly_le hq (m + 1)) (norm_ePoly_le hq m)
              _ ≤ 2 * (2 * (m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
              _ ≤ 2 * (3 * (2 : ℝ) ^ (m + 1)) := by
                  gcongr; exact two_mul_add_one_le_three_mul_two_pow (m + 1)
              _ = 6 * (2 : ℝ) ^ (m + 1) := by ring
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [one_div]
        calc
          ‖(qPochhammer q (q ^ 2) n)⁻¹‖ ≤ Mβ := hMβ n
          _ = Mβ * 1 := (mul_one Mβ).symm
          _ ≤ max 6 Mβ * (2 : ℝ) ^ n :=
            mul_le_mul (le_max_right _ _) (one_le_pow₀ (by norm_num)) (by norm_num)
              (le_trans (by norm_num) (le_max_left 6 Mβ))
    have hbp := (four_pairs hq0 hq).2.2.2.2.2.2.1
    have hres := baileyLemma_limit_tsum (a := 1) (Q := q ^ 2) hQ0 hQ1 one_ne_zero ha hbp hgrowth
    have hLHS :
        ∑' j : ℕ, (1 : ℂ) ^ j * (q ^ 2) ^ (j ^ 2) * (1 / qPochhammer q (q ^ 2) j) = F0 q := by
      unfold F0
      congr 1; funext j
      rw [one_pow, one_mul, ← pow_mul, mul_one_div]
    have hRHS : ∑' r : ℕ, (1 : ℂ) ^ r * (q ^ 2) ^ (r ^ 2) * alpha_F0 q r =
        ∑' r : ℕ, q ^ (2 * r ^ 2) * alpha_F0 q r := by
      congr 1; funext r
      rw [one_pow, one_mul, ← pow_mul]
    rw [one_mul, hLHS, hRHS] at hres
    exact hres

/-- **Proposition 8.11.2 (second identity)** (`p7:prop:a34`, eq. `p7:eq:F1hecke`).
`(q^4; q^2)_∞ ∑_{n ≥ 0} q^{2n^2 + 2n} / (q^3; q^2)_n = ∑_{r ≥ 0} q^{2r^2 + 2r} α^{(F₁)}_r`. -/
theorem F1_hecke {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 4) (q ^ 2) *
        (∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / qPochhammer (q ^ 3) (q ^ 2) n) =
      ∑' r : ℕ, q ^ (2 * r ^ 2 + 2 * r) * alpha_F1 q r := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_pow (by norm_num), zero_pow (by norm_num), qPochhammerInf_zero_left, one_mul]
    rw [tsum_eq_single 0, tsum_eq_single 0]
    · simp [alpha_F1, ePoly]
    · intro r hr
      have hne : 2 * r ^ 2 + 2 * r ≠ 0 := by positivity
      simp [zero_pow hne]
    · intro n hn
      have hne : 2 * n ^ 2 + 2 * n ≠ 0 := by positivity
      simp [zero_pow hne]
  · have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have ha : ∀ k : ℕ, q ^ 2 * (q ^ 2) ^ (k + 1) ≠ 1 := by
      intro k h
      have h1 : ‖q ^ 2 * (q ^ 2) ^ (k + 1)‖ = 1 := by rw [h, norm_one]
      rw [norm_mul, norm_pow (q ^ 2)] at h1
      have hlt : ‖q ^ 2‖ * ‖q ^ 2‖ ^ (k + 1) < 1 := by
        calc
          ‖q ^ 2‖ * ‖q ^ 2‖ ^ (k + 1) ≤ ‖q ^ 2‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hQ1.le
          _ = ‖q ^ 2‖ := mul_one _
          _ < 1 := hQ1
      linarith
    have hq3 : ∀ k : ℕ, q ^ 3 * (q ^ 2) ^ k ≠ 1 := by
      intro k h
      have h1 : ‖q ^ 3 * (q ^ 2) ^ k‖ = 1 := by rw [h, norm_one]
      rw [norm_mul, norm_pow, norm_pow, norm_pow] at h1
      have hlt : ‖q‖ ^ 3 * (‖q‖ ^ 2) ^ k < 1 := by
        calc
          ‖q‖ ^ 3 * (‖q‖ ^ 2) ^ k ≤ ‖q‖ ^ 3 * 1 := by
            gcongr; exact pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg q])
          _ = ‖q‖ ^ 3 := mul_one _
          _ < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      linarith
    obtain ⟨Mβ, hMβ_pos, hMβ⟩ := qPochhammer_inv_norm_bdd hQ1 hq3
    have h1pq_pos : 0 < ‖1 + q‖ := by
      have hlt : 0 < 1 - ‖q‖ := by linarith
      have htri : 1 - ‖q‖ ≤ ‖1 + q‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-q)
        simp only [sub_neg_eq_add, norm_one, norm_neg] at h
        exact h
      linarith
    have hgrowth : ∃ C R : ℝ, ∀ n : ℕ,
        ‖alpha_F1 q n‖ ≤ C * R ^ n ∧ ‖1 / qPochhammer (q ^ 3) (q ^ 2) n‖ ≤ C * R ^ n := by
      refine ⟨max (6 / ‖1 + q‖) Mβ, 2, fun n ↦ ⟨?_, ?_⟩⟩
      · have hle : ‖alpha_F1 q n‖ ≤ (6 / ‖1 + q‖) * (2 : ℝ) ^ n := by
          simp only [alpha_F1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]
          have hqpow : ‖q‖ ^ (n ^ 2 + n) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
          have hnum : ‖1 + q ^ (2 * n + 1)‖ ≤ 2 := by
            calc
              ‖1 + q ^ (2 * n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * n + 1)‖ := norm_add_le _ _
              _ = 1 + ‖q‖ ^ (2 * n + 1) := by rw [norm_one, norm_pow]
              _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
              _ = 2 := by norm_num
          have hfrac : ‖1 + q ^ (2 * n + 1)‖ / ‖1 + q‖ ≤ 2 / ‖1 + q‖ := by gcongr
          calc
            ‖q‖ ^ (n ^ 2 + n) * (‖1 + q ^ (2 * n + 1)‖ / ‖1 + q‖) * ‖ePoly q n‖
              ≤ 1 * (2 / ‖1 + q‖) * (3 * (2 : ℝ) ^ n) := by
                gcongr
                exact (norm_ePoly_le hq n).trans (two_mul_add_one_le_three_mul_two_pow n)
            _ = (6 / ‖1 + q‖) * (2 : ℝ) ^ n := by ring
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [one_div]
        calc
          ‖(qPochhammer (q ^ 3) (q ^ 2) n)⁻¹‖ ≤ Mβ := hMβ n
          _ = Mβ * 1 := (mul_one Mβ).symm
          _ ≤ max (6 / ‖1 + q‖) Mβ * (2 : ℝ) ^ n :=
            mul_le_mul (le_max_right _ _) (one_le_pow₀ (by norm_num)) (by norm_num)
              (le_trans (by positivity) (le_max_left _ _))
    have hbp := (four_pairs hq0 hq).2.2.2.2.2.2.2
    have hres := baileyLemma_limit_tsum (a := q ^ 2) (Q := q ^ 2) hQ0 hQ1 hQ0 ha hbp hgrowth
    have hq4 : q ^ 2 * q ^ 2 = q ^ 4 := by ring
    have hexp : ∀ n : ℕ, (q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) = q ^ (2 * n ^ 2 + 2 * n) := by
      intro n; rw [← pow_mul, ← pow_mul, ← pow_add, add_comm]
    have hLHS : ∑' j : ℕ, (q ^ 2) ^ j * (q ^ 2) ^ (j ^ 2) * (1 / qPochhammer (q ^ 3) (q ^ 2) j) =
        ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / qPochhammer (q ^ 3) (q ^ 2) n := by
      congr 1; funext j; rw [hexp j, mul_one_div]
    have hRHS : ∑' r : ℕ, (q ^ 2) ^ r * (q ^ 2) ^ (r ^ 2) * alpha_F1 q r =
        ∑' r : ℕ, q ^ (2 * r ^ 2 + 2 * r) * alpha_F1 q r := by
      congr 1; funext r; rw [hexp r]
    rw [hq4, hLHS, hRHS] at hres
    exact hres

/-! ### Row 8.11.4: The `σ = -1` transform (`p7:prop:sigma-1`) -/

/-- **Proposition 8.11.4** (`p7:prop:sigma-1`). For `0 < ‖q‖ < 1` and a Bailey pair `(α, β)`
relative to `a = 1` in base `q` with exponential growth bound, both sides converge absolutely
and `∑ (-1; q)_n q^{C(n+1, 2)} β_n = ((-q)_∞ / (q)_∞) ∑ ((-1; q)_n q^{C(n+1, 2)} / (-q)_n) α_n`. -/
theorem sigma_minus_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {α β : ℕ → ℂ} (hbp : BaileyPair 1 q α β)
    (hgrowth : ∃ C R : ℝ, ∀ n : ℕ, ‖α n‖ ≤ C * R ^ n ∧ ‖β n‖ ≤ C * R ^ n) :
    Summable (fun n : ℕ ↦ qPochhammer (-1) q n * q ^ ((n + 1).choose 2) * β n) ∧
    Summable (fun n : ℕ ↦
      (qPochhammer (-1) q n * q ^ ((n + 1).choose 2) / qPochhammer (-q) q n) * α n) ∧
    ∑' n : ℕ, qPochhammer (-1) q n * q ^ ((n + 1).choose 2) * β n =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          (qPochhammer (-1) q n * q ^ ((n + 1).choose 2) / qPochhammer (-q) q n) * α n := by
  have hrho : ∀ n : ℕ, rhoCoeff 1 q (-1) n = qPochhammer (-1) q n * q ^ ((n + 1).choose 2) := by
    intro n
    simp only [rhoCoeff, one_mul, div_neg, div_one]
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hch, pow_add, neg_pow q n]
    calc
      qPochhammer (-1) q n * (-1 : ℂ) ^ n * q ^ (n.choose 2) * ((-1 : ℂ) ^ n * q ^ n)
        = qPochhammer (-1) q n * (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) *
            (q ^ (n.choose 2) * q ^ n) := by ring
      _ = qPochhammer (-1) q n * (q ^ (n.choose 2) * q ^ n) := by
          rw [← mul_pow]; norm_num
  have ha : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
    intro k h
    rw [one_mul] at h
    have h1 : ‖q ^ (k + 1)‖ = 1 := by rw [h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
    linarith
  have hmq : ∀ k : ℕ, (-q) * q ^ k ≠ 1 := by
    intro k h
    have h1 : ‖(-q) * q ^ k‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_neg, norm_pow, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
    linarith
  have hdenρ : ∀ n : ℕ, qPochhammer ((1 : ℂ) * q / (-1)) q n ≠ 0 := by
    intro n
    rw [one_mul, div_neg, div_one]
    exact qPochhammer_ne_zero (fun k _ ↦ hmq k)
  obtain ⟨C, R, hCR⟩ := hgrowth
  have hsumβ : Summable (fun n : ℕ ↦ qPochhammer (-1) q n * q ^ ((n + 1).choose 2) * β n) := by
    have h := (summable_norm_rhoCoeff_mul (a := 1) (ρ := -1) hq1 (fun n ↦ (hCR n).2)).of_norm
    simpa only [hrho] using h
  have hsumα : Summable (fun n : ℕ ↦
      (qPochhammer (-1) q n * q ^ ((n + 1).choose 2) / qPochhammer (-q) q n) * α n) := by
    obtain ⟨M, hM_pos, hM⟩ := qPochhammer_inv_norm_bdd hq1 hmq
    have hbase := (summable_norm_rhoCoeff_mul (a := 1) (ρ := -1) hq1 (fun n ↦ (hCR n).1)).mul_left M
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase)
    rw [← hrho n, div_eq_mul_inv, mul_right_comm, norm_mul, mul_comm]
    gcongr
    exact hM n
  have heq := baileyLemma_rho hq0 hq1 ha (by norm_num) hdenρ hbp ⟨C, R, hCR⟩
  simp only [one_mul, div_neg, div_one, hrho] at heq
  exact ⟨hsumβ, hsumα, heq⟩

/-! ### Row 8.11.6: Hecke evaluation of `A_n(a, 0, q)` (`p7:lem:heckeA`) -/

/-- Pentagonal-type exponent `h(j) = -j(3j+1)/2` (`p7:eq:hexp`). -/
def hExp (j : ℤ) : ℤ := -(j * (3 * j + 1) / 2)

/-- Helper: `2 ∣ j * (3 * j + 1)` for all `j : ℤ`. -/
private theorem two_dvd_mul_three_add_one (j : ℤ) : (2 : ℤ) ∣ j * (3 * j + 1) := by
  rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (6 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

/-- Helper: folding rule `h(-j) = h(j) + j` (`p7:eq:fold`). -/
private theorem hExp_neg (j : ℤ) : hExp (-j) = hExp j + j := by
  unfold hExp
  have h1 := two_dvd_mul_three_add_one j
  have h2 := two_dvd_mul_three_add_one (-j)
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have huv : 2 * v = 2 * u - 2 * j := by linear_combination -hv + hu
  omega

/-- Helper: `(-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j` for `j : ℤ`. -/
private theorem neg_one_zpow_neg (j : ℤ) : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- Helper: `2 * (k + 1).choose 2 = k * (k + 1)`. -/
private theorem two_mul_choose_two_succ (k : ℕ) : 2 * (k + 1).choose 2 = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    linarith

/-- Helper: `2 * hExp j = -(j * (3 * j + 1))`. -/
private theorem two_mul_hExp (j : ℤ) : 2 * hExp j = -(j * (3 * j + 1)) := by
  unfold hExp
  obtain ⟨u, hu⟩ := two_dvd_mul_three_add_one j
  rw [hu, Int.mul_ediv_cancel_left u (by norm_num)]
  ring

/-- Helper: `qPochhammer (x / b) q k * b ^ k = ∏ i ∈ range k, (b - x * q^i)` for `b ≠ 0`. -/
private theorem qPochhammer_div_mul_pow (x b q : ℂ) (hb : b ≠ 0) (k : ℕ) :
    qPochhammer (x / b) q k * b ^ k = ∏ i ∈ Finset.range k, (b - x * q ^ i) := by
  unfold qPochhammer
  rw [show b ^ k = ∏ _i ∈ Finset.range k, b by rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [hb]

/-- Helper: `∏ i ∈ range k, (0 - (a * q) * q^i) = (-a)^k * q^{(k+1).choose 2}`. -/
private theorem prod_zero_sub_aq_pow (a q : ℂ) (k : ℕ) :
    ∏ i ∈ Finset.range k, ((0 : ℂ) - a * q * q ^ i) =
      (-a) ^ k * q ^ ((k + 1).choose 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hch : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hch, pow_add, pow_add, pow_succ q k]
    ring

/-- Helper: general `b → 0` limit of `Andrews86.thm_three` for `a ≠ 0`, `n ≥ 1`. -/
private theorem andrewsA_b0_limit {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    Andrews86.andrewsA a 0 q n =
      ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * a ^ (-(n : ℤ)) *
        q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) / qPochhammer q q n +
      ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (-a) ^ (n - 1) * q ^ (n.choose 2) *
        (1 - a * q ^ (2 * n))) *
        (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
          (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
              (qPochhammer q q j * ((-a) ^ j * q ^ ((j + 1).choose 2)))) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  -- Choose `b m = (‖a‖ * ‖q‖^(m + 1) * ((1 + ‖q‖) / 2) : ℂ)` so `b m → 0` and avoids `a * q^(k+1)`
  let b : ℕ → ℂ := fun m ↦ ((‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2) : ℝ) : ℂ)
  have hb_pos : ∀ m : ℕ, 0 < ‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2) := fun m ↦ by positivity
  have hb_ne : ∀ m : ℕ, b m ≠ 0 := fun m ↦ Complex.ofReal_ne_zero.mpr (hb_pos m).ne'
  have hb_norm : ∀ m : ℕ, ‖b m‖ = ‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2) := fun m ↦ by
    dsimp only [b]; rw [Complex.norm_real, Real.norm_of_nonneg (hb_pos m).le]
  have hb_lim : Filter.Tendsto b Filter.atTop (nhds (0 : ℂ)) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ ‖q‖ ^ (m + 1)) Filter.atTop (nhds (0 : ℝ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq1).comp (Filter.tendsto_add_atTop_nat 1)
    have hr : Filter.Tendsto (fun m : ℕ ↦ ‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2))
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
    simpa only [b, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr
  have hab : ∀ m k : ℕ, (a * q / b m) * q ^ k ≠ 1 := by
    intro m k heq
    have hmul : a * q ^ (k + 1) = b m := by
      have h1 : a * q * q ^ k = b m := by
        have h := congrArg (· * b m) heq
        field_simp [hb_ne m] at h
        linear_combination h
      rwa [mul_assoc, ← pow_succ'] at h1
    have hnm : ‖a‖ * ‖q‖ ^ (k + 1) = ‖b m‖ := by
      rw [← hmul, norm_mul, norm_pow]
    rw [hb_norm m] at hnm
    have hmid1 : ‖q‖ < (1 + ‖q‖) / 2 := by linarith
    have hmid2 : (1 + ‖q‖) / 2 < 1 := by linarith
    rcases le_or_gt k m with hkm | hmk
    · have hpow_le : ‖q‖ ^ (m + 1) ≤ ‖q‖ ^ (k + 1) :=
        pow_le_pow_of_le_one hqpos.le hq1.le (by omega)
      have hlt : ‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2) < ‖a‖ * ‖q‖ ^ (k + 1) := by
        calc
          ‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2)
            < ‖a‖ * ‖q‖ ^ (m + 1) * 1 := by gcongr
          _ = ‖a‖ * ‖q‖ ^ (m + 1) := mul_one _
          _ ≤ ‖a‖ * ‖q‖ ^ (k + 1) := by gcongr
      linarith
    · have hpow_le : ‖q‖ ^ (k + 1) ≤ ‖q‖ ^ (m + 2) :=
        pow_le_pow_of_le_one hqpos.le hq1.le (by omega)
      have hlt : ‖a‖ * ‖q‖ ^ (k + 1) < ‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2) := by
        calc
          ‖a‖ * ‖q‖ ^ (k + 1) ≤ ‖a‖ * ‖q‖ ^ (m + 2) := by gcongr
          _ = ‖a‖ * ‖q‖ ^ (m + 1) * ‖q‖ := by rw [pow_succ]; ring
          _ < ‖a‖ * ‖q‖ ^ (m + 1) * ((1 + ‖q‖) / 2) := by gcongr
      linarith
  have hfin_prod : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (l : ℕ → ℂ),
      (∀ i ∈ s, Filter.Tendsto (fun m ↦ f i m) Filter.atTop (nhds (l i))) →
      Filter.Tendsto (fun m ↦ ∏ i ∈ s, f i m) Filter.atTop (nhds (∏ i ∈ s, l i)) := by
    intro s f l; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hs
      simpa only [Finset.prod_insert hk] using
        (hs k (Finset.mem_insert_self k s)).mul (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  have hfin_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (l : ℕ → ℂ),
      (∀ i ∈ s, Filter.Tendsto (fun m ↦ f i m) Filter.atTop (nhds (l i))) →
      Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
    intro s f l; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hs
      simpa only [Finset.sum_insert hk] using
        (hs k (Finset.mem_insert_self k s)).add (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  have hpoch_b : ∀ k : ℕ, Filter.Tendsto (fun m ↦ qPochhammer (b m) q k) Filter.atTop (nhds 1) := by
    intro k
    simpa only [Function.comp_def, qPochhammer_zero_left] using
      ((continuous_qPochhammer q k).tendsto 0).comp hb_lim
  have hpoch_bq : ∀ k : ℕ,
      Filter.Tendsto (fun m ↦ qPochhammer (b m * q) q k) Filter.atTop (nhds 1) := by
    intro k
    have hmul : Filter.Tendsto (fun m ↦ b m * q) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hb_lim.mul (tendsto_const_nhds (x := q))
    simpa only [Function.comp_def, qPochhammer_zero_left] using
      ((continuous_qPochhammer q k).tendsto 0).comp hmul
  have hprod_aq : ∀ k : ℕ,
      Filter.Tendsto (fun m ↦ ∏ i ∈ Finset.range k, (b m - a * q * q ^ i)) Filter.atTop
        (nhds ((-a) ^ k * q ^ ((k + 1).choose 2))) := by
    intro k
    rw [← prod_zero_sub_aq_pow a q k]
    exact hfin_prod _ _ _ fun i _ ↦ hb_lim.sub tendsto_const_nhds
  -- Left-hand limit: `andrewsA a (b m) q n → andrewsA a 0 q n`
  have hlim_L : Filter.Tendsto (fun m ↦ Andrews86.andrewsA a (b m) q n) Filter.atTop
      (nhds (Andrews86.andrewsA a 0 q n)) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Andrews86.andrewsA, zero_mul, qPochhammer_zero_left, div_one]
    have hpre : Filter.Tendsto
        (fun m ↦ (-1 : ℂ) ^ (n' + 1) * qPochhammer (a * q) q n' *
          (1 - a * q ^ (2 * (n' + 1))) * q ^ ((n' + 1).choose 2) /
          qPochhammer (b m * q) q (n' + 1)) Filter.atTop
        (nhds ((-1 : ℂ) ^ (n' + 1) * qPochhammer (a * q) q n' *
          (1 - a * q ^ (2 * (n' + 1))) * q ^ ((n' + 1).choose 2))) := by
      have h := (tendsto_const_nhds (x := (-1 : ℂ) ^ (n' + 1) * qPochhammer (a * q) q n' *
        (1 - a * q ^ (2 * (n' + 1))) * q ^ ((n' + 1).choose 2))).div
        (hpoch_bq (n' + 1)) one_ne_zero
      rwa [div_one] at h
    have hsum : Filter.Tendsto
        (fun m ↦ ∑ j ∈ Finset.range (n' + 2),
          qPochhammer (b m) q j * q ^ ((j : ℤ) * (1 - (n' + 1 : ℤ))) * a ^ (-(j : ℤ)) /
            qPochhammer q q j) Filter.atTop
        (nhds (∑ j ∈ Finset.range (n' + 2),
          1 * q ^ ((j : ℤ) * (1 - (n' + 1 : ℤ))) * a ^ (-(j : ℤ)) / qPochhammer q q j)) := by
      refine hfin_sum _ _ _ fun j _ ↦ ?_
      exact (((hpoch_b j).mul tendsto_const_nhds).mul tendsto_const_nhds).div_const _
    simpa only [one_mul] using hpre.mul hsum
  -- Eventually `‖b m‖ < 1`, so `thm_three` holds
  have hb_small : ∀ᶠ m in Filter.atTop, ‖b m‖ < 1 := by
    have h0 : Filter.Tendsto (fun m ↦ ‖b m‖) Filter.atTop (nhds (0 : ℝ)) := by
      simpa only [norm_zero] using hb_lim.norm
    exact h0.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Iio 1))
  let RHS_m : ℕ → ℂ := fun m ↦
    ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer (b m) q n *
      a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
        (qPochhammer (b m * q) q n * qPochhammer q q n) +
    ((-1 : ℂ) ^ n * q ^ (n.choose 2) *
      (∏ i ∈ Finset.range (n - 1), (b m - a * q * q ^ i)) * (1 - a * q ^ (2 * n)) /
        qPochhammer (b m * q) q n) *
      (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
        (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer (b m) q j *
          a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
            (qPochhammer q q j * ∏ i ∈ Finset.range j, (b m - a * q * q ^ i)))
  have hev_eq : ∀ᶠ m in Filter.atTop, Andrews86.andrewsA a (b m) q n = RHS_m m := by
    filter_upwards [hb_small] with m hm
    have hb' : ∀ k : ℕ, b m * q ^ (k + 1) ≠ 1 := by
      intro k h1
      have hlt : ‖b m * q ^ (k + 1)‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc
          ‖b m‖ * ‖q‖ ^ (k + 1) ≤ ‖b m‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hqpos.le hq1.le) (norm_nonneg _)
          _ < 1 := by linarith
      rw [h1, norm_one] at hlt
      exact lt_irrefl _ hlt
    have h3 := (Andrews86.thm_three hq0 hq1 ha0 ha (hb_ne m) hb' (hab m)).2 n hn
    rw [h3]
    dsimp only [RHS_m]
    refine congrArg (fun x : ℂ ↦ _ + x) ?_
    have hpre : (b m) ^ (n - 1) * qPochhammer (a * q / b m) q (n - 1) =
        ∏ i ∈ Finset.range (n - 1), (b m - a * q * q ^ i) := by
      rw [mul_comm, qPochhammer_div_mul_pow (a * q) (b m) q (hb_ne m) (n - 1)]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [mul_assoc ((-1 : ℂ) ^ n * q ^ (n.choose 2)), hpre]
    · refine congrArg (fun x : ℂ ↦ (1 : ℂ) + x) ?_
      apply Finset.sum_congr rfl
      intro j _
      have hden_j : qPochhammer (a * q / b m) q j * (b m) ^ j =
          ∏ i ∈ Finset.range j, (b m - a * q * q ^ i) :=
        qPochhammer_div_mul_pow (a * q) (b m) q (hb_ne m) j
      have hbmj : (b m) ^ j ≠ 0 := pow_ne_zero j (hb_ne m)
      have hbmz : (b m) ^ (-(j : ℤ)) = ((b m) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [hbmz, ← hden_j]
      field_simp [hbmj]
  have hlim_R : Filter.Tendsto RHS_m Filter.atTop (nhds
      (((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * a ^ (-(n : ℤ)) *
        q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) / qPochhammer q q n +
      ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (-a) ^ (n - 1) * q ^ (n.choose 2) *
        (1 - a * q ^ (2 * n))) *
        (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
          (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
              (qPochhammer q q j * ((-a) ^ j * q ^ ((j + 1).choose 2)))))) := by
    dsimp only [RHS_m]
    have hterm1 : Filter.Tendsto
        (fun m ↦ ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer (b m) q n *
          a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
            (qPochhammer (b m * q) q n * qPochhammer q q n)) Filter.atTop
        (nhds (((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * a ^ (-(n : ℤ)) *
          q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) / qPochhammer q q n)) := by
      have hnum : Filter.Tendsto
          (fun m ↦ (-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer (b m) q n *
            a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) Filter.atTop
          (nhds ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * 1 *
            a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n)))) :=
        ((((tendsto_const_nhds.mul (hpoch_b n)).mul tendsto_const_nhds).mul
          tendsto_const_nhds).mul tendsto_const_nhds)
      have hden : Filter.Tendsto (fun m ↦ qPochhammer (b m * q) q n * qPochhammer q q n)
          Filter.atTop (nhds (1 * qPochhammer q q n)) :=
        (hpoch_bq n).mul tendsto_const_nhds
      rw [mul_one] at hnum
      rw [one_mul] at hden
      exact hnum.div hden (qPochhammer_self_ne_zero hq1 n)
    have hpre2 : Filter.Tendsto
        (fun m ↦ (-1 : ℂ) ^ n * q ^ (n.choose 2) *
          (∏ i ∈ Finset.range (n - 1), (b m - a * q * q ^ i)) * (1 - a * q ^ (2 * n)) /
            qPochhammer (b m * q) q n) Filter.atTop
        (nhds ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (-a) ^ (n - 1) * q ^ (n.choose 2) *
          (1 - a * q ^ (2 * n)))) := by
      have hch_sub : (n - 1 + 1).choose 2 = n.choose 2 := by congr 1; omega
      have hnum : Filter.Tendsto
          (fun m ↦ (-1 : ℂ) ^ n * q ^ (n.choose 2) *
            (∏ i ∈ Finset.range (n - 1), (b m - a * q * q ^ i)) * (1 - a * q ^ (2 * n)))
          Filter.atTop
          (nhds ((-1 : ℂ) ^ n * q ^ (n.choose 2) *
            ((-a) ^ (n - 1) * q ^ ((n - 1 + 1).choose 2)) * (1 - a * q ^ (2 * n)))) :=
        ((tendsto_const_nhds (x := (-1 : ℂ) ^ n * q ^ (n.choose 2))).mul
          (hprod_aq (n - 1))).mul (tendsto_const_nhds (x := 1 - a * q ^ (2 * n)))
      rw [hch_sub] at hnum
      have hdiv : Filter.Tendsto
          (fun m ↦ (-1 : ℂ) ^ n * q ^ (n.choose 2) *
            (∏ i ∈ Finset.range (n - 1), (b m - a * q * q ^ i)) * (1 - a * q ^ (2 * n)) /
            qPochhammer (b m * q) q n) Filter.atTop
          (nhds (((-1 : ℂ) ^ n * q ^ (n.choose 2) *
            ((-a) ^ (n - 1) * q ^ (n.choose 2)) * (1 - a * q ^ (2 * n))) / 1)) :=
        hnum.div (hpoch_bq n) one_ne_zero
      simpa only [div_one, mul_assoc] using hdiv
    have hsum2 : Filter.Tendsto
        (fun m ↦ 1 + ∑ j ∈ Finset.Icc 1 (n - 1),
          (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer (b m) q j *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
              (qPochhammer q q j * ∏ i ∈ Finset.range j, (b m - a * q * q ^ i))) Filter.atTop
        (nhds (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
          (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
              (qPochhammer q q j * ((-a) ^ j * q ^ ((j + 1).choose 2))))) := by
      refine tendsto_const_nhds.add (hfin_sum _ _ _ fun j _ ↦ ?_)
      have hnum : Filter.Tendsto
          (fun m ↦ qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer (b m) q j *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) Filter.atTop
          (nhds (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * 1 *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)))) :=
        (((tendsto_const_nhds.mul (hpoch_b j)).mul tendsto_const_nhds).mul tendsto_const_nhds)
      rw [mul_one] at hnum
      have hden := (tendsto_const_nhds (x := qPochhammer q q j)).mul (hprod_aq j)
      have hden_ne : qPochhammer q q j * ((-a) ^ j * q ^ ((j + 1).choose 2)) ≠ 0 :=
        mul_ne_zero (qPochhammer_self_ne_zero hq1 j)
          (mul_ne_zero (pow_ne_zero j (neg_ne_zero.mpr ha0)) (pow_ne_zero _ hq0))
      exact hnum.div hden hden_ne
    exact hterm1.add (hpre2.mul hsum2)
  exact tendsto_nhds_unique hlim_L (hlim_R.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- Helper: folding `∑_{|j| < n} (-1)^j q^{h(j)} = 1 + ∑_{j=1}^{n-1} (-1)^j q^{h(j)} (1 + q^j)`. -/
private theorem sum_Ioo_hExp_fold {q : ℂ} (hq0 : q ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j =
      1 + ∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℂ) ^ j * q ^ hExp (j : ℤ) * (1 + q ^ j) := by
  have hsplit : Finset.Ioo (-(n : ℤ)) (n : ℤ) =
      insert 0 ((Finset.Icc (1 : ℤ) (n - 1 : ℤ)) ∪ (Finset.Icc (-(n - 1 : ℤ)) (-1 : ℤ))) := by
    ext j; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have h0_nm : (0 : ℤ) ∉ (Finset.Icc (1 : ℤ) (n - 1 : ℤ)) ∪
      (Finset.Icc (-(n - 1 : ℤ)) (-1 : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (n - 1 : ℤ)) (Finset.Icc (-(n - 1 : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_insert h0_nm, Finset.sum_union hdisj]
  have h0_val : (-1 : ℂ) ^ (0 : ℤ) * q ^ hExp 0 = 1 := by simp [hExp]
  rw [h0_val]
  congr 1
  have hpos : ∑ j ∈ Finset.Icc (1 : ℤ) (n - 1 : ℤ), (-1 : ℂ) ^ j * q ^ hExp j =
      ∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℂ) ^ j * q ^ hExp (j : ℤ) := by
    refine Finset.sum_nbij' (fun x ↦ x.toNat) (fun m ↦ (m : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx; omega
    · intro m _; simp
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      have hcast : ((x.toNat : ℕ) : ℤ) = x := by omega
      rw [← zpow_natCast (-1 : ℂ), hcast]
  have hneg : ∑ j ∈ Finset.Icc (-(n - 1 : ℤ)) (-1 : ℤ), (-1 : ℂ) ^ j * q ^ hExp j =
      ∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℂ) ^ j * q ^ hExp (j : ℤ) * q ^ j := by
    refine Finset.sum_nbij' (fun x ↦ (-x).toNat) (fun m ↦ -(m : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx; omega
    · intro m _; simp
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      set m : ℕ := (-x).toNat
      have hx_eq : x = -(m : ℤ) := by omega
      rw [hx_eq, neg_one_zpow_neg, zpow_natCast, hExp_neg, zpow_add₀ hq0, zpow_natCast]
      ring
  rw [hpos, hneg, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Lemma 8.11.6** (`p7:lem:heckeA`). Hecke evaluations of `A_n(1, 0, q)` (for `n ≥ 1`)
and `A_n(q, 0, q)` (for `n ≥ 0`). -/
theorem hecke_A_b0 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∀ n ≥ 1,
      Andrews86.andrewsA 1 0 q n =
        (-1 : ℂ) ^ n * q ^ (-(n.choose 2 : ℤ)) * (1 + q ^ n) -
          q ^ (n ^ 2 - n) * (1 - q ^ (2 * n)) *
            ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j) ∧
    (∀ n : ℕ,
      Andrews86.andrewsA q 0 q n =
        q ^ (n ^ 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) *
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j) := by
  have ha1 : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
    intro k h
    rw [one_mul] at h
    have h1 : ‖q ^ (k + 1)‖ = 1 := by rw [h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
    linarith
  have haq : ∀ k : ℕ, q * q ^ (k + 1) ≠ 1 := by
    intro k h
    have h1 : ‖q * q ^ (k + 1)‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_pow, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (k + 2) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    linarith
  have h1q : 1 - q ≠ 0 := by
    intro h
    have h1 : ‖q‖ = 1 := by rw [sub_eq_zero.mp h |>.symm, norm_one]
    linarith
  have h1qk : ∀ k : ℕ, 1 ≤ k → 1 - q ^ k ≠ 0 := by
    intro k hk h
    have h1 : ‖q ^ k‖ = 1 := by rw [sub_eq_zero.mp h |>.symm, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    linarith
  constructor
  · -- Case `a = 1`, `n ≥ 1`
    intro n hn
    rw [andrewsA_b0_limit hq0 hq1 one_ne_zero ha1 hn]
    simp only [one_mul, one_zpow, mul_one]
    have hterm1 : ((-1 : ℂ) ^ n * qPochhammer q q (n - 1) * q ^ (-(n.choose 2 : ℤ)) *
        (1 - q ^ (2 * n))) / qPochhammer q q n =
        (-1 : ℂ) ^ n * q ^ (-(n.choose 2 : ℤ)) * (1 + q ^ n) := by
      have hsplit : qPochhammer q q n = qPochhammer q q (n - 1) * (1 - q ^ n) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, qPochhammer_succ_right]
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      have hdiff : 1 - q ^ (2 * n) = (1 - q ^ n) * (1 + q ^ n) := by
        rw [show 2 * n = n + n by omega, pow_add]; ring
      rw [hsplit, hdiff]
      have hne1 := qPochhammer_self_ne_zero hq1 (n - 1)
      have hne2 := h1qk n hn
      field_simp [hne1, hne2]
    have hpre2 : (-1 : ℂ) ^ n * q ^ (n.choose 2) * (-1 : ℂ) ^ (n - 1) * q ^ (n.choose 2) *
        (1 - q ^ (2 * n)) = -(q ^ (n ^ 2 - n) * (1 - q ^ (2 * n))) := by
      have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - 1) = -1 := by
        rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul,
          neg_one_sq, one_pow, one_mul]
      have hexp : n.choose 2 + n.choose 2 = n ^ 2 - n := by
        have hch : 2 * n.choose 2 = (n - 1) * n := by
          have := two_mul_choose_two_succ (n - 1)
          rwa [Nat.sub_add_cancel hn] at this
        have hle : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
        have hsq : (n - 1) * n = n ^ 2 - n := by
          rw [sq, Nat.sub_mul, one_mul]
        omega
      calc
        (-1 : ℂ) ^ n * q ^ (n.choose 2) * (-1 : ℂ) ^ (n - 1) * q ^ (n.choose 2) *
            (1 - q ^ (2 * n))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - 1)) * (q ^ (n.choose 2) * q ^ (n.choose 2)) *
              (1 - q ^ (2 * n)) := by ring
        _ = -(q ^ (n ^ 2 - n) * (1 - q ^ (2 * n))) := by
            rw [hsign, ← pow_add, hexp]; ring
    have hsum2 : 1 + ∑ j ∈ Finset.Icc 1 (n - 1),
          (qPochhammer q q (j - 1) * (1 - q ^ (2 * j)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
            (qPochhammer q q j * ((-1 : ℂ) ^ j * q ^ ((j + 1).choose 2))) =
        ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j := by
      rw [sum_Ioo_hExp_fold hq0 hn]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hsplit : qPochhammer q q j = qPochhammer q q (j - 1) * (1 - q ^ j) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, qPochhammer_succ_right]
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have hdiff : 1 - q ^ (2 * j) = (1 - q ^ j) * (1 + q ^ j) := by
        rw [show 2 * j = j + j by omega, pow_add]; ring
      have hqdiv : q ^ (-((j ^ 2 : ℕ) : ℤ)) / q ^ ((j + 1).choose 2) = q ^ hExp (j : ℤ) := by
        rw [← zpow_natCast q ((j + 1).choose 2), ← zpow_sub₀ hq0]
        congr 1
        have hchZ : 2 * (((j + 1).choose 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
          exact_mod_cast two_mul_choose_two_succ j
        have hh := two_mul_hExp (j : ℤ)
        push_cast
        linarith
      have hneg_inv : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j := by
        rw [← inv_pow, inv_neg, inv_one]
      have hne1 := qPochhammer_self_ne_zero hq1 (j - 1)
      have hne2 := h1qk j hj1
      have hne3 : q ^ ((j + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
      have hne4 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      rw [hsplit, hdiff]
      calc
        qPochhammer q q (j - 1) * ((1 - q ^ j) * (1 + q ^ j)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) /
            (qPochhammer q q (j - 1) * (1 - q ^ j) * ((-1 : ℂ) ^ j * q ^ ((j + 1).choose 2)))
          = ((-1 : ℂ) ^ j)⁻¹ * (q ^ (-((j ^ 2 : ℕ) : ℤ)) / q ^ ((j + 1).choose 2)) *
              (1 + q ^ j) := by field_simp [hne1, hne2, hne3, hne4]
        _ = (-1 : ℂ) ^ j * q ^ hExp (j : ℤ) * (1 + q ^ j) := by rw [hneg_inv, hqdiv]
    rw [hterm1, hpre2, hsum2]
    ring
  · -- Case `a = q`, `n ≥ 0`
    intro n
    cases n with
    | zero =>
      simp only [Andrews86.andrewsA, sq, mul_zero, pow_zero, zero_add, pow_one,
        div_self h1q, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zpow_zero,
        hExp, Int.zero_ediv, mul_one]
    | succ m =>
      set n := m + 1
      have hn : 1 ≤ n := Nat.succ_pos m
      rw [andrewsA_b0_limit hq0 hq1 hq0 haq hn]
      have hq2_split : ∀ k : ℕ, 1 ≤ k →
          qPochhammer (q * q) q (k - 1) / qPochhammer q q k = 1 / (1 - q) := by
        intro k hk
        have hs : qPochhammer q q k = (1 - q) * qPochhammer (q * q) q (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, qPochhammer_succ_left]
        have hne : qPochhammer (q * q) q (k - 1) ≠ 0 := by
          apply qPochhammer_ne_zero; intro i _; rw [mul_assoc, ← pow_succ']; exact haq i
        rw [hs, mul_comm (1 - q), ← div_div, div_self hne]
      -- Simplify term 1
      have hterm1 : ((-1 : ℂ) ^ n * qPochhammer (q * q) q (n - 1) * q ^ (-(n : ℤ)) *
          q ^ (-(n.choose 2 : ℤ)) * (1 - q * q ^ (2 * n))) / qPochhammer q q n =
          ((1 - q ^ (2 * n + 1)) / (1 - q)) *
            ((-1 : ℂ) ^ n * q ^ (-(((n + 1).choose 2 : ℕ) : ℤ))) := by
        have hpow : q ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) =
            q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ hq0]
          congr 1
          have hch : (n + 1).choose 2 = n.choose 2 + n := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
          rw [hch]; push_cast; ring
        have h2n1 : q * q ^ (2 * n) = q ^ (2 * n + 1) := (pow_succ' q (2 * n)).symm
        rw [h2n1]
        have hqne := qPochhammer_self_ne_zero hq1 n
        have hs := hq2_split n hn
        calc
          (-1 : ℂ) ^ n * qPochhammer (q * q) q (n - 1) * q ^ (-(n : ℤ)) *
              q ^ (-(n.choose 2 : ℤ)) * (1 - q ^ (2 * n + 1)) / qPochhammer q q n
            = (qPochhammer (q * q) q (n - 1) / qPochhammer q q n) * (1 - q ^ (2 * n + 1)) *
                ((-1 : ℂ) ^ n * (q ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)))) := by ring
          _ = ((1 - q ^ (2 * n + 1)) / (1 - q)) *
                ((-1 : ℂ) ^ n * q ^ (-(((n + 1).choose 2 : ℕ) : ℤ))) := by
              rw [hs, hpow]; ring
      -- Simplify prefactor of term 2
      have hpre2 : (-1 : ℂ) ^ n * q ^ (n.choose 2) * (-q) ^ (n - 1) * q ^ (n.choose 2) *
          (1 - q * q ^ (2 * n)) =
          -((1 - q ^ (2 * n + 1)) / (1 - q)) * q ^ (n ^ 2 - 1) * (1 - q) := by
        have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - 1) = -1 := by
          rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul,
            neg_one_sq, one_pow, one_mul]
        have hexp : n.choose 2 + (n - 1) + n.choose 2 = n ^ 2 - 1 := by
          have hch : 2 * n.choose 2 = (n - 1) * n := by
            have := two_mul_choose_two_succ (n - 1)
            rwa [Nat.sub_add_cancel hn] at this
          have hle : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
          have hsq : (n - 1) * n = n ^ 2 - n := by rw [sq, Nat.sub_mul, one_mul]
          omega
        rw [neg_pow q (n - 1), show q * q ^ (2 * n) = q ^ (2 * n + 1) from (pow_succ' q _).symm]
        calc
          (-1 : ℂ) ^ n * q ^ (n.choose 2) * ((-1 : ℂ) ^ (n - 1) * q ^ (n - 1)) *
              q ^ (n.choose 2) * (1 - q ^ (2 * n + 1))
            = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - 1)) *
                (q ^ (n.choose 2) * q ^ (n - 1) * q ^ (n.choose 2)) * (1 - q ^ (2 * n + 1)) := by
              ring
          _ = -(q ^ (n ^ 2 - 1) * (1 - q ^ (2 * n + 1))) := by
              rw [hsign, ← pow_add, ← pow_add, hexp]; ring
          _ = -((1 - q ^ (2 * n + 1)) / (1 - q)) * q ^ (n ^ 2 - 1) * (1 - q) := by
              field_simp [h1q]
      -- Simplify `(1 - q) * I'_n` (`p7:eq:lhsfinal`)
      let I' : ℂ := 1 + ∑ j ∈ Finset.Icc 1 (n - 1),
        (qPochhammer (q * q) q (j - 1) * (1 - q * q ^ (2 * j)) *
          q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
            (qPochhammer q q j * ((-q) ^ j * q ^ ((j + 1).choose 2)))
      have h1q_I' : (1 - q) * I' =
          1 - q -
            ∑ i ∈ Finset.Icc (-(n : ℤ)) (-2 : ℤ), (-1 : ℂ) ^ i * q ^ (hExp i + 1) -
            ∑ j ∈ Finset.Icc (1 : ℤ) ((n - 1 : ℕ) : ℤ), (-1 : ℂ) ^ j * q ^ (hExp j + 1) := by
        dsimp only [I']
        rw [mul_add, mul_one, Finset.mul_sum]
        have hterm_j : ∀ j ∈ Finset.Icc 1 (n - 1),
            (1 - q) * ((qPochhammer (q * q) q (j - 1) * (1 - q * q ^ (2 * j)) *
              q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
                (qPochhammer q q j * ((-q) ^ j * q ^ ((j + 1).choose 2)))) =
            (-1 : ℂ) ^ j * q ^ (hExp (-((j : ℤ) + 1)) + 1) -
              (-1 : ℂ) ^ j * q ^ (hExp (j : ℤ) + 1) := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hs := hq2_split j hj1
          have h2j1 : q * q ^ (2 * j) = q ^ (2 * j + 1) := (pow_succ' q (2 * j)).symm
          have hneg_inv : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j := by
            rw [← inv_pow, inv_neg, inv_one]
          have hpow1 : q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) /
              (q ^ j * q ^ ((j + 1).choose 2)) = q ^ (hExp (-((j : ℤ) + 1)) + 1) := by
            rw [← zpow_add₀ hq0, ← pow_add, ← zpow_natCast q (j + (j + 1).choose 2),
              ← zpow_sub₀ hq0]
            congr 1
            have hchZ : 2 * (((j + 1).choose 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
              exact_mod_cast two_mul_choose_two_succ j
            have hh := two_mul_hExp (-((j : ℤ) + 1))
            push_cast
            linarith
          have hpow2 : q ^ (hExp (-((j : ℤ) + 1)) + 1) * q ^ (2 * j + 1) =
              q ^ (hExp (j : ℤ) + 1) := by
            rw [← zpow_natCast q (2 * j + 1), ← zpow_add₀ hq0]
            congr 1
            have h1 := two_mul_hExp (j : ℤ)
            have h2 := two_mul_hExp (-((j : ℤ) + 1))
            push_cast
            linarith
          have hqne1 : q ^ j ≠ 0 := pow_ne_zero j hq0
          have hqne2 : q ^ ((j + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
          have hne_s : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
          rw [neg_pow q j, h2j1]
          calc
            (1 - q) * ((qPochhammer (q * q) q (j - 1) * (1 - q ^ (2 * j + 1)) *
                q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
                  (qPochhammer q q j * ((-1 : ℂ) ^ j * q ^ j * q ^ ((j + 1).choose 2))))
              = ((1 - q) * (qPochhammer (q * q) q (j - 1) / qPochhammer q q j)) *
                  ((-1 : ℂ) ^ j)⁻¹ *
                  (q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) /
                    (q ^ j * q ^ ((j + 1).choose 2))) * (1 - q ^ (2 * j + 1)) := by
                field_simp [hqne1, hqne2, hne_s]
            _ = (-1 : ℂ) ^ j * q ^ (hExp (-((j : ℤ) + 1)) + 1) * (1 - q ^ (2 * j + 1)) := by
                rw [hs, mul_one_div_cancel h1q, one_mul, hneg_inv, hpow1]
            _ = (-1 : ℂ) ^ j * q ^ (hExp (-((j : ℤ) + 1)) + 1) -
                  (-1 : ℂ) ^ j * (q ^ (hExp (-((j : ℤ) + 1)) + 1) * q ^ (2 * j + 1)) := by ring
            _ = (-1 : ℂ) ^ j * q ^ (hExp (-((j : ℤ) + 1)) + 1) -
                  (-1 : ℂ) ^ j * q ^ (hExp (j : ℤ) + 1) := by rw [hpow2]
        rw [Finset.sum_congr rfl hterm_j, Finset.sum_sub_distrib]
        have hsum_neg : ∑ j ∈ Finset.Icc 1 (n - 1),
              (-1 : ℂ) ^ j * q ^ (hExp (-((j : ℤ) + 1)) + 1) =
            -(∑ i ∈ Finset.Icc (-(n : ℤ)) (-2 : ℤ), (-1 : ℂ) ^ i * q ^ (hExp i + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_nbij' (fun j ↦ -((j : ℤ) + 1)) (fun i ↦ (-i - 1).toNat) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj; omega
          · intro i hi; simp only [Finset.mem_Icc] at hi; omega
          · intro j _
            have hsign : (-1 : ℂ) ^ (-((j : ℤ) + 1)) = -((-1 : ℂ) ^ j) := by
              rw [neg_one_zpow_neg, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
                zpow_natCast, pow_succ]
              ring
            rw [hsign]; ring
        have hsum_pos : ∑ j ∈ Finset.Icc 1 (n - 1), (-1 : ℂ) ^ j * q ^ (hExp (j : ℤ) + 1) =
            ∑ j ∈ Finset.Icc (1 : ℤ) ((n - 1 : ℕ) : ℤ), (-1 : ℂ) ^ j * q ^ (hExp j + 1) := by
          refine Finset.sum_nbij' (fun j ↦ (j : ℤ)) (fun x ↦ x.toNat) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
          · intro j _; simp
          · intro x hx; simp only [Finset.mem_Icc] at hx; omega
          · intro j _; rw [zpow_natCast]
        rw [hsum_neg, hsum_pos]
        ring
      -- Collapse `q * ∑_{|j| ≤ n} (-1)^j q^{h(j)}` (`p7:eq:rhsfinal`)
      have hcollapse : (1 - q) * I' =
          (-1 : ℂ) ^ n * q ^ (1 - ((n ^ 2 : ℕ) : ℤ) - (((n + 1).choose 2 : ℕ) : ℤ)) -
            q * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j := by
        rw [h1q_I']
        have hsplit : Finset.Icc (-(n : ℤ)) (n : ℤ) =
            insert 0 (insert (-1 : ℤ) (insert (n : ℤ)
              (Finset.Icc (-(n : ℤ)) (-2 : ℤ) ∪ Finset.Icc (1 : ℤ) ((n - 1 : ℕ) : ℤ)))) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc (-(n : ℤ)) (-2 : ℤ))
            (Finset.Icc (1 : ℤ) ((n - 1 : ℕ) : ℤ)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
        have hqmul : q * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j =
            ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ (hExp j + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [zpow_add₀ hq0, zpow_one]; ring
        rw [hqmul, hsplit, Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega),
          Finset.sum_union hdisj]
        have h0v : (-1 : ℂ) ^ (0 : ℤ) * q ^ (hExp 0 + 1) = q := by simp [hExp]
        have hm1v : (-1 : ℂ) ^ (-1 : ℤ) * q ^ (hExp (-1) + 1) = -1 := by
          have : hExp (-1) = -1 := by decide
          rw [this]; norm_num
        have hnv : q ^ (1 - ((n ^ 2 : ℕ) : ℤ) - (((n + 1).choose 2 : ℕ) : ℤ)) =
            q ^ (hExp (n : ℤ) + 1) := by
          congr 1
          have hchZ : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
            exact_mod_cast two_mul_choose_two_succ n
          have hh := two_mul_hExp (n : ℤ)
          push_cast
          linarith
        rw [h0v, hm1v, zpow_natCast (-1 : ℂ) n, hnv]
        ring
      -- Combine term 1 and term 2
      rw [hterm1, hpre2]
      have hq_exp : q ^ (n ^ 2 - 1) * q = q ^ (n ^ 2) := by
        rw [← pow_succ]
        congr 1
      have hq_exp2 : q ^ (n ^ 2 - 1) *
          q ^ (1 - ((n ^ 2 : ℕ) : ℤ) - (((n + 1).choose 2 : ℕ) : ℤ)) =
          q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) := by
        rw [← zpow_natCast q (n ^ 2 - 1), ← zpow_add₀ hq0]
        congr 1
        have h1 : 1 ≤ n ^ 2 := by nlinarith
        rw [Nat.cast_sub h1]; push_cast; ring
      have hrew : -((1 - q ^ (2 * n + 1)) / (1 - q)) * q ^ (n ^ 2 - 1) * (1 - q) * I' =
          -((1 - q ^ (2 * n + 1)) / (1 - q)) * q ^ (n ^ 2 - 1) * ((1 - q) * I') := by ring
      rw [show (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
          (qPochhammer (q * q) q (j - 1) * (1 - q * q ^ (2 * j)) *
            q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ))) /
              (qPochhammer q q j * ((-q) ^ j * q ^ ((j + 1).choose 2)))) = I' from rfl]
      rw [hrew, hcollapse]
      calc
        (1 - q ^ (2 * n + 1)) / (1 - q) * ((-1 : ℂ) ^ n * q ^ (-(((n + 1).choose 2 : ℕ) : ℤ))) +
            -((1 - q ^ (2 * n + 1)) / (1 - q)) * q ^ (n ^ 2 - 1) *
              ((-1 : ℂ) ^ n * q ^ (1 - ((n ^ 2 : ℕ) : ℤ) - (((n + 1).choose 2 : ℕ) : ℤ)) -
                q * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j)
          = (1 - q ^ (2 * n + 1)) / (1 - q) *
              ((-1 : ℂ) ^ n * q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) -
                (-1 : ℂ) ^ n * (q ^ (n ^ 2 - 1) *
                  q ^ (1 - ((n ^ 2 : ℕ) : ℤ) - (((n + 1).choose 2 : ℕ) : ℤ))) +
                (q ^ (n ^ 2 - 1) * q) *
                  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j) := by ring
        _ = q ^ (n ^ 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) *
              ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j := by
            rw [hq_exp, hq_exp2]; ring

/-! ### Row 8.11.5: Reduction of (A1) and (A2) (`p7:prop:a3red`) -/

/-- Helper: `hExp j ≥ -(m * (3 * m + 1) / 2)` for `j ∈ Finset.Icc (-m) m`. -/
private theorem hExp_ge_of_abs_le {m : ℕ} {j : ℤ} (h1 : -(m : ℤ) ≤ j) (h2 : j ≤ m) :
    hExp (m : ℤ) ≤ hExp j := by
  have hm := two_mul_hExp (m : ℤ)
  have hj := two_mul_hExp j
  have hsq : j ^ 2 ≤ (m : ℤ) ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (Int.natCast_nonneg m)]; exact abs_le.mpr ⟨h1, h2⟩)
  nlinarith

/-- Helper: strict inequality `hExp (m : ℤ) < hExp j` for `j ∈ Icc (-m) m`, `j ≠ m`, `1 ≤ m`. -/
private theorem hExp_lt_of_ne {m : ℕ} (hm1 : 1 ≤ m) {j : ℤ}
    (h1 : -(m : ℤ) ≤ j) (h2 : j ≤ m) (hne : j ≠ m) :
    hExp (m : ℤ) < hExp j := by
  have hm := two_mul_hExp (m : ℤ)
  have hj := two_mul_hExp j
  have hlt : j ≤ (m : ℤ) - 1 := by omega
  nlinarith

/-- Helper: polynomial growth bound for `andrewsA' 1 0 q n` on `0 < ‖q‖ < 1`. -/
private theorem norm_andrewsA'_one_le {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    ‖Andrews86.andrewsA' 1 0 q n‖ ≤ 6 * (2 : ℝ) ^ n := by
  cases n with
  | zero =>
    simp only [Andrews86.andrewsA', Andrews86.andrewsA, pow_zero, mul_one, norm_one]
    norm_num
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    rw [Andrews86.andrewsA', one_pow, one_mul, (hecke_A_b0 hq0 hq1).1 n hn, mul_sub]
    have hpow1 : q ^ (n ^ 2) * q ^ (-(n.choose 2 : ℤ)) = q ^ ((n + 1).choose 2) := by
      rw [← zpow_natCast q (n ^ 2), ← zpow_natCast q ((n + 1).choose 2), ← zpow_add₀ hq0]
      congr 1
      have h1 : 2 * n.choose 2 = (n - 1) * n := by
        have := two_mul_choose_two_succ (n - 1); rwa [Nat.sub_add_cancel hn] at this
      have h2 := two_mul_choose_two_succ n
      have h1Z : 2 * (n.choose 2 : ℤ) = ((n : ℤ) - 1) * (n : ℤ) := by
        have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [← this]; exact_mod_cast h1
      have h2Z : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast h2
      push_cast; linarith
    have ht1 : ‖q ^ (n ^ 2) * ((-1 : ℂ) ^ n * q ^ (-(n.choose 2 : ℤ)) * (1 + q ^ n))‖ ≤ 2 := by
      have hrew : q ^ (n ^ 2) * ((-1 : ℂ) ^ n * q ^ (-(n.choose 2 : ℤ)) * (1 + q ^ n)) =
          (-1 : ℂ) ^ n * (q ^ (n ^ 2) * q ^ (-(n.choose 2 : ℤ))) * (1 + q ^ n) := by ring
      rw [hrew, hpow1, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      have h1 : ‖q‖ ^ ((n + 1).choose 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      have h2 : ‖1 + q ^ n‖ ≤ 2 := by
        calc
          ‖1 + q ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ n‖ := norm_add_le _ _
          _ = 1 + ‖q‖ ^ n := by rw [norm_one, norm_pow]
          _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq1.le
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (1 + q ^ n), pow_nonneg (norm_nonneg q) ((n + 1).choose 2)]
    have ht2 : ‖q ^ (n ^ 2) * (q ^ (n ^ 2 - n) * (1 - q ^ (2 * n)) *
        ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j)‖ ≤ 4 * (n : ℝ) := by
      have hrew : q ^ (n ^ 2) * (q ^ (n ^ 2 - n) * (1 - q ^ (2 * n)) *
          ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j) =
          (1 - q ^ (2 * n)) * ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hle : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
        have hexp : q ^ (n ^ 2) * q ^ (n ^ 2 - n) * q ^ hExp j =
            q ^ (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j) := by
          rw [← pow_add, show n ^ 2 + (n ^ 2 - n) = 2 * n ^ 2 - n by omega,
            ← zpow_natCast q (2 * n ^ 2 - n), ← zpow_add₀ hq0]
        calc
          q ^ (n ^ 2) * (q ^ (n ^ 2 - n) * (1 - q ^ (2 * n)) * ((-1 : ℂ) ^ j * q ^ hExp j))
            = (1 - q ^ (2 * n)) * ((-1 : ℂ) ^ j * (q ^ (n ^ 2) * q ^ (n ^ 2 - n) * q ^ hExp j)) := by
              ring
          _ = (1 - q ^ (2 * n)) *
                ((-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j)) := by rw [hexp]
      rw [hrew, norm_mul]
      have h1 : ‖1 - q ^ (2 * n)‖ ≤ 2 := by
        calc
          ‖1 - q ^ (2 * n)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * n)‖ := norm_sub_le _ _
          _ = 1 + ‖q‖ ^ (2 * n) := by rw [norm_one, norm_pow]
          _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq1.le
          _ = 2 := by norm_num
      have h2 : ‖∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j)‖ ≤ 2 * (n : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
              ‖(-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j)‖
            ≤ ∑ _j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              simp only [Finset.mem_Ioo] at hj
              have hge : 0 ≤ ((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j := by
                have hmn := hExp_ge_of_abs_le (m := m) (j := j) (by omega) (by omega)
                have hm2 := two_mul_hExp (m : ℤ)
                have hle : n ≤ 2 * n ^ 2 := by nlinarith
                have hsub : ((2 * n ^ 2 - n : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 - (n : ℤ) := by
                  rw [Nat.cast_sub hle]; push_cast; ring
                have hn_eq : (n : ℤ) = (m : ℤ) + 1 := by simp [n]
                rw [hsub, hn_eq]
                nlinarith
              rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
                show (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j) =
                  (((((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j).toNat : ℕ) : ℤ) by omega,
                zpow_natCast, norm_pow]
              exact pow_le_one₀ (norm_nonneg q) hq1.le
          _ ≤ 2 * (n : ℝ) := by
              rw [Finset.sum_const, Int.card_Ioo, nsmul_eq_mul, mul_one]
              have hc : ((n : ℤ) - -(n : ℤ) - 1).toNat = 2 * n - 1 := by omega
              rw [hc]
              have : (2 * n - 1 : ℕ) ≤ 2 * n := Nat.sub_le _ _
              exact_mod_cast this
      calc
        ‖1 - q ^ (2 * n)‖ * ‖∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j)‖
          ≤ 2 * (2 * (n : ℝ)) := by gcongr
        _ = 4 * (n : ℝ) := by ring
    have hfin : (2 : ℝ) + 4 * (n : ℝ) ≤ 6 * (2 : ℝ) ^ n := by
      have h := two_mul_add_one_le_three_mul_two_pow n
      linarith
    exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans hfin)

/-- Helper: polynomial growth bound for `andrewsA' q 0 q n` on `0 < ‖q‖ < 1`. -/
private theorem norm_andrewsA'_q_le {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    ‖Andrews86.andrewsA' q 0 q n‖ ≤ (6 / ‖1 - q‖) * (2 : ℝ) ^ n := by
  have h1q_pos : 0 < ‖1 - q‖ := by
    have htri : 1 - ‖q‖ ≤ ‖1 - q‖ := by
      have h := norm_sub_norm_le (1 : ℂ) q
      rw [norm_one] at h; exact h
    linarith
  rw [Andrews86.andrewsA', (hecke_A_b0 hq0 hq1).2 n]
  have hrew : q ^ n * q ^ (n ^ 2) * (q ^ (n ^ 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) *
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * q ^ hExp j) =
      ((1 - q ^ (2 * n + 1)) / (1 - q)) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hexp : q ^ n * q ^ (n ^ 2) * q ^ (n ^ 2) * q ^ hExp j =
        q ^ (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j) := by
      rw [← pow_add, ← pow_add, show n + n ^ 2 + n ^ 2 = 2 * n ^ 2 + n by ring,
        ← zpow_natCast q (2 * n ^ 2 + n), ← zpow_add₀ hq0]
    calc
      q ^ n * q ^ (n ^ 2) * (q ^ (n ^ 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) *
          ((-1 : ℂ) ^ j * q ^ hExp j))
        = (1 - q ^ (2 * n + 1)) / (1 - q) *
            ((-1 : ℂ) ^ j * (q ^ n * q ^ (n ^ 2) * q ^ (n ^ 2) * q ^ hExp j)) := by ring
      _ = (1 - q ^ (2 * n + 1)) / (1 - q) *
            ((-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j)) := by rw [hexp]
  rw [hrew, norm_mul, norm_div]
  have h1 : ‖1 - q ^ (2 * n + 1)‖ ≤ 2 := by
    calc
      ‖1 - q ^ (2 * n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * n + 1)‖ := norm_sub_le _ _
      _ = 1 + ‖q‖ ^ (2 * n + 1) := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq1.le
      _ = 2 := by norm_num
  have h2 : ‖∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j)‖ ≤ 2 * (n : ℝ) + 1 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ‖(-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j)‖
        ≤ ∑ _j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_Icc] at hj
          have hge : 0 ≤ ((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j := by
            have hmn := hExp_ge_of_abs_le (m := n) (j := j) hj.1 hj.2
            have hn2 := two_mul_hExp (n : ℤ)
            push_cast; nlinarith
          rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
            show (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j) =
              (((((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j).toNat : ℕ) : ℤ) by omega,
            zpow_natCast, norm_pow]
          exact pow_le_one₀ (norm_nonneg q) hq1.le
      _ = 2 * (n : ℝ) + 1 := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have hc : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
          rw [hc]; push_cast; ring
  calc
    ‖1 - q ^ (2 * n + 1)‖ / ‖1 - q‖ *
        ‖∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * q ^ (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j)‖
      ≤ (2 / ‖1 - q‖) * (3 * (2 : ℝ) ^ n) := by
        gcongr
        exact h2.trans (two_mul_add_one_le_three_mul_two_pow n)
    _ = (6 / ‖1 - q‖) * (2 : ℝ) ^ n := by ring

/-- Helper: two polynomials in `ℂ[X]` agreeing on `{z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}` are equal. -/
private theorem poly_eq_of_eval_eq_on_punct_disc {P Q : Polynomial ℂ}
    (h : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → P.eval z = Q.eval z) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let N := (P - Q).natDegree + 1
  let S : Finset ℂ := (Finset.range N).image (fun k : ℕ ↦ ((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ))
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range N
    · intro a b hab
      have h1 : (((a : ℝ) + 2)⁻¹ : ℝ) = (((b : ℝ) + 2)⁻¹ : ℝ) := Complex.ofReal_inj.mp hab
      have h2 : (a : ℝ) + 2 = (b : ℝ) + 2 := inv_injective h1
      exact_mod_cast (show (a : ℝ) = (b : ℝ) by linarith)
  have hsub_roots : S.val ⊆ (P - Q).roots := by
    intro z hz
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    rw [Finset.mem_val, Finset.mem_image] at hz
    obtain ⟨k, _, rfl⟩ := hz
    have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    have hlt : ((k : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    have hnm : ‖((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ)‖ = ((k : ℝ) + 2)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact h _ (by rw [hnm]; exact hpos) (by rw [hnm]; exact hlt)
  have hle : S.card ≤ (P - Q).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub_roots)
  have hdeg := Polynomial.card_roots' (P - Q)
  omega

/-- Helper: `(X; X)_n` as a polynomial in `ℂ[X]`. -/
private noncomputable def qPochSelfPoly (n : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range n, (1 - Polynomial.X ^ (i + 1))

private theorem qPochSelfPoly_eval (z : ℂ) (n : ℕ) :
    (qPochSelfPoly n).eval z = qPochhammer z z n := by
  simp only [qPochSelfPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, qPochhammer]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ']

/-- Helper: `eval` of a finite sum of polynomials. -/
private theorem eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s

/-- Helper: `coeff` of a finite sum of polynomials in `ℤ[X]`. -/
private theorem finset_sum_coeff_int {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℤ k) f s

/-- Helper: `qPochhammer z z n * andrewsA' 1 0 z n` is polynomial in `z`. -/
private theorem exists_poly_mul_andrewsA'_one (n : ℕ) :
    ∃ Q : Polynomial ℂ, ∀ z : ℂ, qPochhammer z z n ≠ 0 →
      Q.eval z = qPochhammer z z n * Andrews86.andrewsA' 1 0 z n := by
  cases n with
  | zero =>
    refine ⟨1, fun z _ ↦ by simp [Andrews86.andrewsA', Andrews86.andrewsA]⟩
  | succ m =>
    let Q : Polynomial ℂ :=
      Polynomial.C ((-1 : ℂ) ^ (m + 1)) * qPochSelfPoly m * (1 - Polynomial.X ^ (2 * (m + 1))) *
        ∑ j ∈ Finset.range (m + 2),
          Polynomial.X ^ ((m + 1) ^ 2 + (m + 1).choose 2 - j * m) *
            ∏ k ∈ Finset.range (m + 1 - j), (1 - (Polynomial.X : Polynomial ℂ) ^ (j + k + 1))
    refine ⟨Q, fun z hz ↦ ?_⟩
    have hz_ne_zero : ∀ j ∈ Finset.range (m + 2), qPochhammer z z j ≠ 0 := by
      intro j hj h0
      apply hz
      rw [qPochhammer_split z z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), h0, zero_mul]
    by_cases hz0 : z = 0
    · subst hz0
      simp only [Q, Andrews86.andrewsA', Andrews86.andrewsA, one_pow, one_mul,
        zero_pow (show (m + 1) ^ 2 ≠ 0 by positivity), zero_mul, mul_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_poly]
      have hsum0 : ∑ j ∈ Finset.range (m + 2),
          (0 : ℂ) ^ ((m + 1) ^ 2 + (m + 1).choose 2 - j * m) *
            (∏ k ∈ Finset.range (m + 1 - j),
              (1 - (Polynomial.X : Polynomial ℂ) ^ (j + k + 1))).eval 0 = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpos : 0 < (m + 1) ^ 2 + (m + 1).choose 2 - j * m := by
          have : j * m ≤ (m + 1) * m := Nat.mul_le_mul_right m hjle
          have : (m + 1) * m < (m + 1) ^ 2 := by nlinarith
          omega
        rw [zero_pow hpos.ne', zero_mul]
      rw [hsum0, mul_zero]
    · simp only [Q, Andrews86.andrewsA', Andrews86.andrewsA, one_pow, one_mul, one_zpow,
        zero_mul, qPochhammer_zero_left, div_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_poly, qPochSelfPoly_eval]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hprod_eval : (∏ k ∈ Finset.range (m + 1 - j),
          (1 - (Polynomial.X : Polynomial ℂ) ^ (j + k + 1))).eval z =
          qPochhammer (z * z ^ j) z (m + 1 - j) := by
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_pow, Polynomial.eval_X, qPochhammer]
        apply Finset.prod_congr rfl
        intro k _
        congr 1; rw [pow_succ, pow_add]; ring
      rw [hprod_eval]
      have hsplit : qPochhammer z z (m + 1) =
          qPochhammer z z j * qPochhammer (z * z ^ j) z (m + 1 - j) :=
        qPochhammer_split z z hjle
      have hexp_le : j * m ≤ (m + 1) ^ 2 + (m + 1).choose 2 := by
        have : j * m ≤ (m + 1) * m := Nat.mul_le_mul_right m hjle
        nlinarith
      have hpow_eq : z ^ ((m + 1) ^ 2 + (m + 1).choose 2 - j * m) =
          z ^ ((m + 1) ^ 2) * z ^ ((m + 1).choose 2) * z ^ ((j : ℤ) * (1 - (m + 1 : ℤ))) := by
        rw [← pow_add, ← zpow_natCast z ((m + 1) ^ 2 + (m + 1).choose 2),
          ← zpow_natCast z ((m + 1) ^ 2 + (m + 1).choose 2 - j * m), ← zpow_add₀ hz0]
        congr 1
        rw [Nat.cast_sub hexp_le]; push_cast; ring
      have hjne := hz_ne_zero j hj
      rw [hsplit, hpow_eq]
      field_simp [hjne]

/-- Helper: `qPochhammer z z n * andrewsA' z 0 z n` is polynomial in `z`. -/
private theorem exists_poly_mul_andrewsA'_q (n : ℕ) :
    ∃ Q : Polynomial ℂ, ∀ z : ℂ, qPochhammer z z n ≠ 0 →
      Q.eval z = qPochhammer z z n * Andrews86.andrewsA' z 0 z n := by
  cases n with
  | zero =>
    refine ⟨1, fun z _ ↦ by simp [Andrews86.andrewsA', Andrews86.andrewsA]⟩
  | succ m =>
    let Q : Polynomial ℂ :=
      Polynomial.C ((-1 : ℂ) ^ (m + 1)) *
        (∏ i ∈ Finset.range m, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 2))) *
        (1 - Polynomial.X ^ (2 * (m + 1) + 1)) *
        ∑ j ∈ Finset.range (m + 2),
          Polynomial.X ^ ((m + 1) + (m + 1) ^ 2 + (m + 1).choose 2 - j * (m + 1)) *
            ∏ k ∈ Finset.range (m + 1 - j), (1 - (Polynomial.X : Polynomial ℂ) ^ (j + k + 1))
    refine ⟨Q, fun z hz ↦ ?_⟩
    have hz_ne_zero : ∀ j ∈ Finset.range (m + 2), qPochhammer z z j ≠ 0 := by
      intro j hj h0
      apply hz
      rw [qPochhammer_split z z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), h0, zero_mul]
    by_cases hz0 : z = 0
    · subst hz0
      simp only [Q, Andrews86.andrewsA', Andrews86.andrewsA,
        zero_pow (show m + 1 ≠ 0 by positivity), zero_mul, mul_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_poly]
      have hsum0 : ∑ j ∈ Finset.range (m + 2),
          (0 : ℂ) ^ ((m + 1) + (m + 1) ^ 2 + (m + 1).choose 2 - j * (m + 1)) *
            (∏ k ∈ Finset.range (m + 1 - j),
              (1 - (Polynomial.X : Polynomial ℂ) ^ (j + k + 1))).eval 0 = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpos : 0 < (m + 1) + (m + 1) ^ 2 + (m + 1).choose 2 - j * (m + 1) := by
          have : j * (m + 1) ≤ (m + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right (m + 1) hjle
          omega
        rw [zero_pow hpos.ne', zero_mul]
      rw [hsum0, mul_zero]
    · simp only [Q, Andrews86.andrewsA', Andrews86.andrewsA,
        zero_mul, qPochhammer_zero_left, div_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_poly]
      have hpm : (∏ i ∈ Finset.range m, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 2))).eval z =
          qPochhammer (z * z) z m := by
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_pow, Polynomial.eval_X, qPochhammer]
        apply Finset.prod_congr rfl
        intro i _; congr 1; rw [pow_add, pow_two]; ring
      rw [hpm, show z * z ^ (2 * (m + 1)) = z ^ (2 * (m + 1) + 1) from (pow_succ' z _).symm]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hprod_eval : (∏ k ∈ Finset.range (m + 1 - j),
          (1 - (Polynomial.X : Polynomial ℂ) ^ (j + k + 1))).eval z =
          qPochhammer (z * z ^ j) z (m + 1 - j) := by
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_pow, Polynomial.eval_X, qPochhammer]
        apply Finset.prod_congr rfl
        intro k _; congr 1; rw [pow_succ, pow_add]; ring
      rw [hprod_eval]
      have hsplit : qPochhammer z z (m + 1) =
          qPochhammer z z j * qPochhammer (z * z ^ j) z (m + 1 - j) :=
        qPochhammer_split z z hjle
      have hexp_le : j * (m + 1) ≤ (m + 1) + (m + 1) ^ 2 + (m + 1).choose 2 := by
        have : j * (m + 1) ≤ (m + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right (m + 1) hjle
        omega
      have hpow_eq : z ^ ((m + 1) + (m + 1) ^ 2 + (m + 1).choose 2 - j * (m + 1)) =
          z ^ (m + 1) * z ^ ((m + 1) ^ 2) * z ^ ((m + 1).choose 2) *
            z ^ ((j : ℤ) * (1 - (m + 1 : ℤ))) * z ^ (-(j : ℤ)) := by
        rw [← pow_add, ← pow_add,
          ← zpow_natCast z ((m + 1) + (m + 1) ^ 2 + (m + 1).choose 2),
          ← zpow_natCast z ((m + 1) + (m + 1) ^ 2 + (m + 1).choose 2 - j * (m + 1)),
          ← zpow_add₀ hz0, ← zpow_add₀ hz0]
        congr 1
        rw [Nat.cast_sub hexp_le]; push_cast; ring
      have hjne := hz_ne_zero j hj
      rw [hsplit, hpow_eq]
      field_simp [hjne]

/-- Helper: `A'_n(1, 0; z)` is a polynomial in `ℤ[z]` of lowest degree `C(n + 1, 2)`. -/
private theorem andrewsA'_one_poly (n : ℕ) :
    ∃ P : Polynomial ℤ,
      (∀ z : ℂ, qPochhammer z z n ≠ 0 →
        Andrews86.andrewsA' 1 0 z n = Polynomial.aeval z P) ∧
      (∀ k < (n + 1).choose 2, P.coeff k = 0) ∧
      P.coeff ((n + 1).choose 2) ≠ 0 := by
  cases n with
  | zero =>
    refine ⟨1, ?_, ?_, ?_⟩
    · intro z _; simp [Andrews86.andrewsA', Andrews86.andrewsA]
    · intro k hk; simp at hk
    · simp
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    let e1 (j : ℤ) : ℕ := (((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j).toNat
    have he1_ge : ∀ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
        (n + 1).choose 2 + (n - 1) ≤ e1 j ∧
        (e1 j : ℤ) = ((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j := by
      intro j hj
      simp only [Finset.mem_Ioo] at hj
      have hmn := hExp_ge_of_abs_le (m := m) (j := j) (by omega) (by omega)
      have hm2 := two_mul_hExp (m : ℤ)
      have hchZ : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast two_mul_choose_two_succ n
      have hle : n ≤ 2 * n ^ 2 := by nlinarith
      have hsub : ((2 * n ^ 2 - n : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 - (n : ℤ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have hn_eq : (n : ℤ) = (m : ℤ) + 1 := by simp [n]
      have hval_ge : (((n + 1).choose 2 : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ) ≤
          ((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j := by
        have hm_sub : ((n - 1 : ℕ) : ℤ) = (m : ℤ) := by simp [n]
        rw [hm_sub, hsub]
        have hchM : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
          rw [hchZ, hn_eq]; ring
        have h2n : 2 * (n : ℤ) ^ 2 - (n : ℤ) = 2 * ((m : ℤ) + 1) ^ 2 - ((m : ℤ) + 1) := by
          rw [hn_eq]
        rw [h2n]
        nlinarith
      have hnonneg : 0 ≤ ((2 * n ^ 2 - n : ℕ) : ℤ) + hExp j := by omega
      exact ⟨by dsimp only [e1]; omega, by dsimp only [e1]; omega⟩
    let sgnZ (j : ℤ) : ℤ := if Even j then 1 else -1
    have hsgnZ_cast : ∀ j : ℤ, ((sgnZ j : ℤ) : ℂ) = (-1 : ℂ) ^ j := by
      intro j
      dsimp only [sgnZ]
      split_ifs with hev
      · obtain ⟨k, rfl⟩ := hev
        rw [Int.cast_one, show k + k = 2 * k by ring, zpow_mul]
        norm_num
      · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hev
        rw [Int.cast_neg, Int.cast_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
          zpow_one]
        norm_num
    let P : Polynomial ℤ :=
      Polynomial.C ((-1 : ℤ) ^ n) * Polynomial.X ^ ((n + 1).choose 2) *
        (1 + Polynomial.X ^ n) -
      (1 - Polynomial.X ^ (2 * n)) *
        ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
          Polynomial.C (sgnZ j) * Polynomial.X ^ (e1 j)
    have hP_eval_disc : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 →
        Andrews86.andrewsA' 1 0 z n = Polynomial.aeval z P := by
      intro z hz0 hz1
      have hzne : z ≠ 0 := norm_pos_iff.mp hz0
      rw [Andrews86.andrewsA', one_pow, one_mul, (hecke_A_b0 hzne hz1).1 n hn, mul_sub]
      have hpow1 : z ^ (n ^ 2) * z ^ (-(n.choose 2 : ℤ)) = z ^ ((n + 1).choose 2) := by
        rw [← zpow_natCast z (n ^ 2), ← zpow_natCast z ((n + 1).choose 2), ← zpow_add₀ hzne]
        congr 1
        have h1 : 2 * n.choose 2 = (n - 1) * n := by
          have := two_mul_choose_two_succ (n - 1); rwa [Nat.sub_add_cancel hn] at this
        have h1Z : 2 * (n.choose 2 : ℤ) = ((n : ℤ) - 1) * (n : ℤ) := by
          have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          rw [← this]; exact_mod_cast h1
        have h2Z : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
          exact_mod_cast two_mul_choose_two_succ n
        push_cast; linarith
      have haeval_P : Polynomial.aeval z P =
          (-1 : ℂ) ^ n * z ^ ((n + 1).choose 2) * (1 + z ^ n) -
          (1 - z ^ (2 * n)) *
            ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * z ^ (e1 j) := by
        dsimp only [P]
        rw [map_sub, map_mul, map_mul, Polynomial.aeval_C, eq_intCast, Int.cast_pow,
          Int.cast_neg, Int.cast_one, map_pow, Polynomial.aeval_X, map_add, map_one, map_pow,
          Polynomial.aeval_X, map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X, map_sum]
        congr 2
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul, Polynomial.aeval_C, eq_intCast, hsgnZ_cast j, map_pow, Polynomial.aeval_X]
      rw [haeval_P]
      congr 1
      · calc
          z ^ (n ^ 2) * ((-1 : ℂ) ^ n * z ^ (-(n.choose 2 : ℤ)) * (1 + z ^ n))
            = (-1 : ℂ) ^ n * (z ^ (n ^ 2) * z ^ (-(n.choose 2 : ℤ))) * (1 + z ^ n) := by ring
          _ = (-1 : ℂ) ^ n * z ^ ((n + 1).choose 2) * (1 + z ^ n) := by rw [hpow1]
      · simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hej := (he1_ge j hj).2
        have hle : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
        have hexp : z ^ (n ^ 2) * z ^ (n ^ 2 - n) * z ^ hExp j = z ^ (e1 j) := by
          rw [← pow_add, show n ^ 2 + (n ^ 2 - n) = 2 * n ^ 2 - n by omega,
            ← zpow_natCast z (2 * n ^ 2 - n), ← zpow_add₀ hzne, ← hej, zpow_natCast]
        calc
          z ^ (n ^ 2) * (z ^ (n ^ 2 - n) * (1 - z ^ (2 * n)) * ((-1 : ℂ) ^ j * z ^ hExp j))
            = (1 - z ^ (2 * n)) *
                ((-1 : ℂ) ^ j * (z ^ (n ^ 2) * z ^ (n ^ 2 - n) * z ^ hExp j)) := by ring
          _ = (1 - z ^ (2 * n)) * ((-1 : ℂ) ^ j * z ^ (e1 j)) := by rw [hexp]
    obtain ⟨Q, hQ⟩ := exists_poly_mul_andrewsA'_one n
    have hpoly_eq : Q = qPochSelfPoly n * P.map (algebraMap ℤ ℂ) := by
      apply poly_eq_of_eval_eq_on_punct_disc
      intro z hz0 hz1
      have hzne := qPochhammer_self_ne_zero hz1 n
      rw [hQ z hzne, Polynomial.eval_mul, qPochSelfPoly_eval, Polynomial.eval_map,
        ← Polynomial.aeval_def, hP_eval_disc z hz0 hz1]
    have hP_eval_all : ∀ z : ℂ, qPochhammer z z n ≠ 0 →
        Andrews86.andrewsA' 1 0 z n = Polynomial.aeval z P := by
      intro z hzne
      have h1 := hQ z hzne
      rw [hpoly_eq, Polynomial.eval_mul, qPochSelfPoly_eval, Polynomial.eval_map,
        ← Polynomial.aeval_def] at h1
      exact (mul_right_inj' hzne).mp h1.symm
    have hP_coeff : ∀ k : ℕ, P.coeff k =
        ((-1 : ℤ) ^ n * (if k = (n + 1).choose 2 then 1 else 0) +
          (-1 : ℤ) ^ n * (if k = (n + 1).choose 2 + n then 1 else 0)) -
        ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
          sgnZ j * ((if k = e1 j then 1 else 0) - (if k = e1 j + 2 * n then 1 else 0)) := by
      intro k
      have hP_exp : P =
          (Polynomial.C ((-1 : ℤ) ^ n) * Polynomial.X ^ ((n + 1).choose 2) +
            Polynomial.C ((-1 : ℤ) ^ n) * Polynomial.X ^ ((n + 1).choose 2 + n)) -
          ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
            (Polynomial.C (sgnZ j) * Polynomial.X ^ (e1 j) -
              Polynomial.C (sgnZ j) * Polynomial.X ^ (e1 j + 2 * n)) := by
        dsimp only [P]
        rw [mul_add, mul_one, mul_assoc, ← pow_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [sub_mul, one_mul, mul_left_comm, ← pow_add, add_comm (2 * n)]
      rw [hP_exp, Polynomial.coeff_sub, Polynomial.coeff_add, finset_sum_coeff_int]
      simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_sub, mul_ite, mul_one, mul_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    refine ⟨P, hP_eval_all, ?_, ?_⟩
    · intro k hk
      rw [hP_coeff k]
      have h1 : k ≠ (n + 1).choose 2 := by omega
      have h2 : k ≠ (n + 1).choose 2 + n := by omega
      have hsum : ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
          sgnZ j * ((if k = e1 j then 1 else 0) - (if k = e1 j + 2 * n then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hge := (he1_ge j hj).1
        have h3 : k ≠ e1 j := by omega
        have h4 : k ≠ e1 j + 2 * n := by omega
        simp [h3, h4]
      simp [h1, h2, hsum]
    · rw [hP_coeff ((n + 1).choose 2)]
      have h2 : (n + 1).choose 2 ≠ (n + 1).choose 2 + n := by omega
      simp only [↓reduceIte, mul_one, h2, mul_zero, add_zero]
      by_cases hm0 : m = 0
      · subst hm0
        have hIoo : Finset.Ioo (-((0 + 1 : ℕ) : ℤ)) ((0 + 1 : ℕ) : ℤ) = {0} := by decide
        rw [show n = 1 from rfl, hIoo, Finset.sum_singleton]
        have he0 : e1 0 = 1 := by decide
        have hs0 : sgnZ 0 = 1 := by decide
        rw [he0, hs0]
        norm_num
      · have hn2 : 2 ≤ n := by omega
        have hsum : ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
            sgnZ j * ((if (n + 1).choose 2 = e1 j then 1 else 0) -
              (if (n + 1).choose 2 = e1 j + 2 * n then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hge := (he1_ge j hj).1
          have h3 : (n + 1).choose 2 ≠ e1 j := by omega
          have h4 : (n + 1).choose 2 ≠ e1 j + 2 * n := by omega
          simp [h3, h4]
        rw [hsum, sub_zero]
        exact pow_ne_zero n (by norm_num)

/-- Helper: `A'_n(z, 0; z)` is a polynomial in `ℤ[z]` of lowest degree `C(n + 1, 2)`. -/
private theorem andrewsA'_q_poly (n : ℕ) :
    ∃ P : Polynomial ℤ,
      (∀ z : ℂ, qPochhammer z z n ≠ 0 →
        Andrews86.andrewsA' z 0 z n = Polynomial.aeval z P) ∧
      (∀ k < (n + 1).choose 2, P.coeff k = 0) ∧
      P.coeff ((n + 1).choose 2) ≠ 0 := by
  cases n with
  | zero =>
    refine ⟨1, ?_, ?_, ?_⟩
    · intro z _; simp [Andrews86.andrewsA', Andrews86.andrewsA]
    · intro k hk; simp at hk
    · simp
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    let e2 (j : ℤ) : ℕ := (((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j).toNat
    have he2_n : e2 (n : ℤ) = (n + 1).choose 2 := by
      have hchZ : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast two_mul_choose_two_succ n
      have hh := two_mul_hExp (n : ℤ)
      have heq : ((2 * n ^ 2 + n : ℕ) : ℤ) + hExp (n : ℤ) = (((n + 1).choose 2 : ℕ) : ℤ) := by
        push_cast; linarith
      dsimp only [e2]; omega
    have he2_prop : ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (n + 1).choose 2 ≤ e2 j ∧
        (j ≠ (n : ℤ) → (n + 1).choose 2 < e2 j) ∧
        (e2 j : ℤ) = ((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hge := hExp_ge_of_abs_le (m := n) (j := j) hj.1 hj.2
      have hchZ : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast two_mul_choose_two_succ n
      have hh := two_mul_hExp (n : ℤ)
      have hn_val : ((2 * n ^ 2 + n : ℕ) : ℤ) + hExp (n : ℤ) = (((n + 1).choose 2 : ℕ) : ℤ) := by
        push_cast; linarith
      have hnonneg : 0 ≤ ((2 * n ^ 2 + n : ℕ) : ℤ) + hExp j := by linarith
      refine ⟨by dsimp only [e2]; omega, fun hne ↦ ?_, by dsimp only [e2]; omega⟩
      have hlt := hExp_lt_of_ne hn hj.1 hj.2 hne
      dsimp only [e2]; omega
    let sgnZ (j : ℤ) : ℤ := if Even j then 1 else -1
    have hsgnZ_cast : ∀ j : ℤ, ((sgnZ j : ℤ) : ℂ) = (-1 : ℂ) ^ j := by
      intro j
      dsimp only [sgnZ]
      split_ifs with hev
      · obtain ⟨k, rfl⟩ := hev
        rw [Int.cast_one, show k + k = 2 * k by ring, zpow_mul]; norm_num
      · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hev
        rw [Int.cast_neg, Int.cast_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
          zpow_one]; norm_num
    let G : Polynomial ℤ := ∑ i ∈ Finset.range (2 * n + 1), Polynomial.X ^ i
    let H : Polynomial ℤ := ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      Polynomial.C (sgnZ j) * Polynomial.X ^ (e2 j)
    let P : Polynomial ℤ := G * H
    have hP_eval_disc : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 →
        Andrews86.andrewsA' z 0 z n = Polynomial.aeval z P := by
      intro z hz0 hz1
      have hzne : z ≠ 0 := norm_pos_iff.mp hz0
      have h1z : 1 - z ≠ 0 := by
        intro h; have : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
        linarith
      rw [Andrews86.andrewsA', (hecke_A_b0 hzne hz1).2 n]
      have hG : Polynomial.aeval z G = (1 - z ^ (2 * n + 1)) / (1 - z) := by
        simp only [G, map_sum, map_pow, Polynomial.aeval_X]
        have hgeom := geom_sum_mul z (2 * n + 1)
        have h1 : (∑ i ∈ Finset.range (2 * n + 1), z ^ i) * (1 - z) = 1 - z ^ (2 * n + 1) := by
          linear_combination -hgeom
        exact eq_div_of_mul_eq h1z h1
      have hH : Polynomial.aeval z H =
          z ^ n * z ^ (n ^ 2) * (z ^ (n ^ 2) *
            ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℂ) ^ j * z ^ hExp j) := by
        dsimp only [H]
        rw [map_sum]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hej := (he2_prop j hj).2.2
        rw [map_mul, Polynomial.aeval_C, eq_intCast, hsgnZ_cast j, map_pow, Polynomial.aeval_X]
        have hexp : z ^ n * z ^ (n ^ 2) * z ^ (n ^ 2) * z ^ hExp j = z ^ (e2 j) := by
          rw [← pow_add, ← pow_add, show n + n ^ 2 + n ^ 2 = 2 * n ^ 2 + n by ring,
            ← zpow_natCast z (2 * n ^ 2 + n), ← zpow_add₀ hzne, ← hej, zpow_natCast]
        calc
          (-1 : ℂ) ^ j * z ^ e2 j
            = (-1 : ℂ) ^ j * (z ^ n * z ^ (n ^ 2) * z ^ (n ^ 2) * z ^ hExp j) := by rw [hexp]
          _ = z ^ n * z ^ (n ^ 2) * (z ^ (n ^ 2) * ((-1 : ℂ) ^ j * z ^ hExp j)) := by ring
      simp only [P, map_mul, hG, hH]
      ring
    obtain ⟨Q, hQ⟩ := exists_poly_mul_andrewsA'_q n
    have hpoly_eq : Q = qPochSelfPoly n * P.map (algebraMap ℤ ℂ) := by
      apply poly_eq_of_eval_eq_on_punct_disc
      intro z hz0 hz1
      have hzne := qPochhammer_self_ne_zero hz1 n
      rw [hQ z hzne, Polynomial.eval_mul, qPochSelfPoly_eval, Polynomial.eval_map,
        ← Polynomial.aeval_def, hP_eval_disc z hz0 hz1]
    have hP_eval_all : ∀ z : ℂ, qPochhammer z z n ≠ 0 →
        Andrews86.andrewsA' z 0 z n = Polynomial.aeval z P := by
      intro z hzne
      have h1 := hQ z hzne
      rw [hpoly_eq, Polynomial.eval_mul, qPochSelfPoly_eval, Polynomial.eval_map,
        ← Polynomial.aeval_def] at h1
      exact (mul_right_inj' hzne).mp h1.symm
    have hH_zero : ∀ k < (n + 1).choose 2, H.coeff k = 0 := by
      intro k hk
      simp only [H, finset_sum_coeff_int, Polynomial.coeff_C_mul_X_pow]
      apply Finset.sum_eq_zero
      intro j hj
      have hge := (he2_prop j hj).1
      have hne : k ≠ e2 j := by omega
      simp [hne]
    have hH_low : H.coeff ((n + 1).choose 2) = sgnZ (n : ℤ) := by
      simp only [H, finset_sum_coeff_int, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (n : ℤ)]
      · simp [he2_n]
      · intro j hj hne
        have hgt := (he2_prop j hj).2.1 hne
        have hne' : (n + 1).choose 2 ≠ e2 j := by omega
        simp [hne']
      · intro hnm
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnm
    have hP_coeff : ∀ k : ℕ, P.coeff k =
        ∑ i ∈ Finset.range (2 * n + 1), if i ≤ k then H.coeff (k - i) else 0 := by
      intro k
      have hGH : P = ∑ i ∈ Finset.range (2 * n + 1), Polynomial.X ^ i * H := by
        dsimp only [P, G]; rw [Finset.sum_mul]
      rw [hGH, finset_sum_coeff_int]
      apply Finset.sum_congr rfl
      intro i _
      exact Polynomial.coeff_X_pow_mul' H i k
    refine ⟨P, hP_eval_all, ?_, ?_⟩
    · intro k hk
      rw [hP_coeff k]
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · exact hH_zero (k - i) (by omega)
      · rfl
    · rw [hP_coeff ((n + 1).choose 2)]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hH_low]
        dsimp only [sgnZ]; split_ifs <;> norm_num
      · intro i _ hi0
        split_ifs with hi
        · exact hH_zero ((n + 1).choose 2 - i) (by omega)
        · rfl
      · intro hnm
        exact absurd (Finset.mem_range.mpr (by omega)) hnm

/-- **Proposition 8.11.5** (`p7:prop:a3red`).
* `A'_n(1, 0; q)` and `A'_n(q, 0; q)` are polynomials in `ℤ[q]` of lowest degree `C(n + 1, 2)`.
* Representation of `1 + 2 ψ₀(q)` via `A'_n(1, 0; q)` (`p7:eq:a3bailey`) and equivalence of
  `(A1)` with the residual evaluation (`p7:eq:a3residual`).
* The `(A2)` counterpart with `a = q`: representation of `ψ₁(q)` via `A'_n(q, 0; q)` and
  equivalence of `(A2)` with its residual evaluation. -/
theorem A1_reduced {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ n : ℕ, ∃ P : Polynomial ℤ,
      (∀ z : ℂ, qPochhammer z z n ≠ 0 →
        Andrews86.andrewsA' 1 0 z n = Polynomial.aeval z P) ∧
      (∀ k < (n + 1).choose 2, P.coeff k = 0) ∧
      P.coeff ((n + 1).choose 2) ≠ 0) ∧
    (∀ n : ℕ, ∃ P : Polynomial ℤ,
      (∀ z : ℂ, qPochhammer z z n ≠ 0 →
        Andrews86.andrewsA' z 0 z n = Polynomial.aeval z P) ∧
      (∀ k < (n + 1).choose 2, P.coeff k = 0) ∧
      P.coeff ((n + 1).choose 2) ≠ 0) ∧
    (1 + 2 * psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          (qPochhammer (-1) q n * q ^ ((n + 1).choose 2) / qPochhammer (-q) q n) *
            Andrews86.andrewsA' 1 0 q n) ∧
    ((1 + 2 * psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        (1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
                (1 - q ^ (n + 1)))) ↔
      ∑' n : ℕ,
        (qPochhammer (-1) q n * q ^ ((n + 1).choose 2) / qPochhammer (-q) q n) *
          Andrews86.andrewsA' 1 0 q n =
        1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
                (1 - q ^ (n + 1))) ∧
    (psi1 q =
      (1 - q) * (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ, q ^ ((n + 1).choose 2) * Andrews86.andrewsA' q 0 q n) ∧
    ((psi1 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) + hExp j) *
              (1 - q ^ (2 * n + 1))) ↔
      (1 - q) * ∑' n : ℕ, q ^ ((n + 1).choose 2) * Andrews86.andrewsA' q 0 q n =
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) + hExp j) *
              (1 - q ^ (2 * n + 1))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hpoly1 := andrewsA'_one_poly
  have hpoly2 := andrewsA'_q_poly
  -- Shared nonvanishing hypotheses for parts 3–6
  have ha1 : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
    intro k h; rw [one_mul] at h
    have h1 : ‖q ^ (k + 1)‖ = 1 := by rw [h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
    linarith
  have haq : ∀ k : ℕ, q * q ^ (k + 1) ≠ 1 := by
    intro k h
    have h1 : ‖q * q ^ (k + 1)‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_pow, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (k + 2) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    linarith
  have hb0 : ∀ k : ℕ, (0 : ℂ) * q ^ (k + 1) ≠ 1 := by intro k; simp
  have hmq : ∀ k : ℕ, (-q) * q ^ k ≠ 1 := by
    intro k h
    have h1 : ‖(-q) * q ^ k‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_neg, norm_pow, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
    linarith
  have hpref_ne : qPochhammerInf (-q) q / qPochhammerInf q q ≠ 0 :=
    div_ne_zero (qPochhammerInf_ne_zero hq1 hmq) (qPochhammerInf_self_ne_zero hq1)
  have h1q_pos : 0 < ‖1 - q‖ := by
    have htri : 1 - ‖q‖ ≤ ‖1 - q‖ := by
      have h := norm_sub_norm_le (1 : ℂ) q; rw [norm_one] at h; exact h
    linarith
  -- Step 3: `(A1)` Bailey representation
  have hA1_rep : 1 + 2 * psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          (qPochhammer (-1) q n * q ^ ((n + 1).choose 2) / qPochhammer (-q) q n) *
            Andrews86.andrewsA' 1 0 q n := by
    have hbp : BaileyPair 1 q (Andrews86.andrewsA' 1 0 q) (fun _ ↦ 1) := by
      have h := Andrews86.thm_four hqne hq1 one_ne_zero ha1 hb0
      have hB : Andrews86.andrewsB' 0 q = fun _ ↦ (1 : ℂ) := by
        funext n; simp [Andrews86.andrewsB', qPochhammer_zero_left]
      rwa [hB] at h
    have hgrowth : ∃ C R : ℝ, ∀ n : ℕ,
        ‖Andrews86.andrewsA' 1 0 q n‖ ≤ C * R ^ n ∧ ‖(1 : ℂ)‖ ≤ C * R ^ n := by
      refine ⟨6, 2, fun n ↦ ⟨norm_andrewsA'_one_le hqne hq1 n, ?_⟩⟩
      rw [norm_one]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    obtain ⟨hsumL, _, hsig⟩ := sigma_minus_one hq0 hq1 hbp hgrowth
    have hLHS : ∑' n : ℕ, qPochhammer (-1) q n * q ^ ((n + 1).choose 2) * (1 : ℂ) =
        1 + 2 * psi0 q := by
      rw [hsumL.tsum_eq_zero_add]
      have hch0 : (0 + 1).choose 2 = 0 := by decide
      rw [qPochhammer_zero, hch0, pow_zero, one_mul, mul_one]
      refine congrArg (1 + ·) ?_
      unfold psi0
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [qPochhammer_succ_left, show (1 : ℂ) - (-1) = 2 by norm_num,
        show (-1 : ℂ) * q = -q by ring]
      have hch : (n + 1 + 1).choose 2 = (n + 1) * (n + 2) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]; ring_nf
      rw [hch]; ring
    rw [← hLHS]
    exact hsig
  -- Step 5: `(A2)` Bailey representation
  have hA2_rep : psi1 q =
      (1 - q) * (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ, q ^ ((n + 1).choose 2) * Andrews86.andrewsA' q 0 q n := by
    have hbp : BaileyPairBase q q (Andrews86.andrewsA' q 0 q) (fun _ ↦ 1) := by
      have h := Andrews86.thm_four hqne hq1 hqne haq hb0
      have hB : Andrews86.andrewsB' 0 q = fun _ ↦ (1 : ℂ) := by
        funext n; simp [Andrews86.andrewsB', qPochhammer_zero_left]
      rwa [hB] at h
    have hgrowth : ∃ C R : ℝ, ∀ n : ℕ,
        ‖Andrews86.andrewsA' q 0 q n‖ ≤ C * R ^ n ∧ ‖(1 : ℂ)‖ ≤ C * R ^ n := by
      refine ⟨max (6 / ‖1 - q‖) 1, 2, fun n ↦ ⟨?_, ?_⟩⟩
      · exact (norm_andrewsA'_q_le hqne hq1 n).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [norm_one]
        have h1 : (1 : ℝ) ≤ max (6 / ‖1 - q‖) 1 := le_max_right _ _
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
    have hdenρ : ∀ n : ℕ, qPochhammer (q * q / (-q)) q n ≠ 0 := by
      intro n
      have harg : q * q / (-q) = -q := by field_simp [hqne]
      rw [harg]
      exact qPochhammer_ne_zero (fun k _ ↦ hmq k)
    have hres := baileyLemma_rho (a := q) (Q := q) (ρ := -q) hq0 hq1 haq
      (neg_ne_zero.mpr hqne) hdenρ hbp hgrowth
    have harg : q * q / (-q) = -q := by field_simp [hqne]
    have hrho : ∀ n : ℕ, rhoCoeff q q (-q) n = qPochhammer (-q) q n * q ^ ((n + 1).choose 2) := by
      intro n
      simp only [rhoCoeff, harg]
      have hch : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      rw [hch, pow_add, neg_pow q n]
      calc
        qPochhammer (-q) q n * (-1 : ℂ) ^ n * q ^ (n.choose 2) * ((-1 : ℂ) ^ n * q ^ n)
          = qPochhammer (-q) q n * (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) *
              (q ^ (n.choose 2) * q ^ n) := by ring
        _ = qPochhammer (-q) q n * (q ^ (n.choose 2) * q ^ n) := by
            rw [← mul_pow]; norm_num
    have hLHS : ∑' n : ℕ, rhoCoeff q q (-q) n * (1 : ℂ) = psi1 q := by
      unfold psi1
      congr 1; funext n
      rw [hrho n, mul_one]
      have hch : (n + 1).choose 2 = n * (n + 1) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]; ring_nf
      rw [hch]; ring
    have hRHS_sum : ∑' n : ℕ,
        (rhoCoeff q q (-q) n / qPochhammer (q * q / (-q)) q n) * Andrews86.andrewsA' q 0 q n =
        ∑' n : ℕ, q ^ ((n + 1).choose 2) * Andrews86.andrewsA' q 0 q n := by
      congr 1; funext n
      rw [hrho n, harg, mul_div_cancel_left₀ _ (qPochhammer_ne_zero (fun k _ ↦ hmq k))]
    have hpre_eq : qPochhammerInf (q * q / (-q)) q / qPochhammerInf (q * q) q =
        (1 - q) * (qPochhammerInf (-q) q / qPochhammerInf q q) := by
      rw [harg, qPochhammerInf_shift q hq1]
      have hne1 : 1 - q ≠ 0 := norm_pos_iff.mp h1q_pos
      have hne2 : qPochhammerInf (q * q) q ≠ 0 := by
        apply qPochhammerInf_ne_zero hq1
        intro k; rw [mul_assoc, ← pow_succ']; exact haq k
      field_simp [hne1, hne2]
    rw [hLHS, hRHS_sum, hpre_eq] at hres
    exact hres
  refine ⟨hpoly1, hpoly2, hA1_rep, ?_, hA2_rep, ?_⟩
  · rw [hA1_rep]
    exact mul_right_inj' hpref_ne
  · rw [hA2_rep, mul_assoc (1 - q)]
    rw [mul_left_comm (1 - q)]
    exact mul_right_inj' hpref_ne

/-! ### Row 8.11.7: Andrews' (A1) and (A2) (`p7:thm:a1a2`) -/

/-- Helper: `2 ∣ m * (5 * m - 1)` for all `m : ℕ`. -/
private theorem two_dvd_mul_five_sub_one (m : ℕ) : 2 ∣ m * (5 * m - 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (5 * (k + k) - 1), by ring⟩
  · refine ⟨(2 * k + 1) * (5 * k + 2), ?_⟩
    have h5 : 5 * (2 * k + 1) - 1 = 2 * (5 * k + 2) := by omega
    rw [h5]; ring

/-- **Theorem 8.11.7** (`p7:thm:a1a2`). Andrews' Hecke-type double-sum identities (A1) and (A2)
for `ψ₀(q)` and `ψ₁(q)`. -/
theorem A1_A2 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (1 + 2 * psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        (1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
                (1 - q ^ (n + 1)))) ∧
    (psi1 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) + hExp j) *
              (1 - q ^ (2 * n + 1))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have h1q : 1 - q ≠ 0 := by
    intro h; have : ‖q‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have h1pqk : ∀ k : ℕ, 1 ≤ k → 1 + q ^ k ≠ 0 := by
    intro k hk h
    have h1 : ‖q ^ k‖ = 1 := by
      have : q ^ k = -1 := by linear_combination h
      rw [this, norm_neg, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    linarith
  have hmq : ∀ k : ℕ, (-q) * q ^ k ≠ 1 := by
    intro k h
    have h1 : ‖(-q) * q ^ k‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_neg, norm_pow, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
    linarith
  have hred := A1_reduced hq0 hq1
  constructor
  · -- (A1)
    rw [hred.2.2.2.1]
    have hsum_f : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1))) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (norm_nonneg q) hq1))
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)
    have hsum_g : Summable (fun n : ℕ ↦
        ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          (-1 : ℂ) ^ j *
            q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
            (1 - q ^ (n + 1))) := by
      have hdom : Summable (fun n : ℕ ↦ (12 : ℝ) * (‖q‖ ^ (n ^ 2) * (2 : ℝ) ^ n)) :=
        (summable_gaussian_sq (norm_nonneg q) hq1 (by norm_num)).mul_left 12
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom)
      set m := n + 1
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ Finset.Ioo (-(m : ℤ)) (m : ℤ),
          ‖(-1 : ℂ) ^ j * q ^ (((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j) * (1 - q ^ m)‖ ≤
            2 * ‖q‖ ^ (n ^ 2) := by
        intro j hj
        simp only [Finset.mem_Ioo] at hj
        have hge : ((n ^ 2 : ℕ) : ℤ) ≤ ((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j := by
          have hmn := hExp_ge_of_abs_le (m := n) (j := j) (by omega) (by omega)
          have hn2 := two_mul_hExp (n : ℤ)
          have h2dvd : 2 ∣ m * (5 * m - 1) := two_dvd_mul_five_sub_one m
          have hdivZ : 2 * ((m * (5 * m - 1) / 2 : ℕ) : ℤ) = (m : ℤ) * (5 * (m : ℤ) - 1) := by
            obtain ⟨u, hu⟩ := h2dvd
            have h1 : m * (5 * m - 1) / 2 = u := by omega
            rw [h1]
            have hsub : ((5 * m - 1 : ℕ) : ℤ) = 5 * (m : ℤ) - 1 := by omega
            have huZ : (m : ℤ) * ((5 * m - 1 : ℕ) : ℤ) = 2 * (u : ℤ) := by exact_mod_cast hu
            rw [hsub] at huZ
            linarith
          have hmZ : (m : ℤ) = (n : ℤ) + 1 := by simp [m]
          rw [hmZ] at hdivZ
          rw [Nat.cast_pow]
          nlinarith
        have h1m : ‖1 - q ^ m‖ ≤ 2 := by
          calc
            ‖1 - q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ m‖ := norm_sub_le _ _
            _ = 1 + ‖q‖ ^ m := by rw [norm_one, norm_pow]
            _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq1.le
            _ = 2 := by norm_num
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          show (((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j) =
            (((((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j).toNat : ℕ) : ℤ) by omega,
          zpow_natCast, norm_pow]
        have hqle : ‖q‖ ^ (((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j).toNat ≤ ‖q‖ ^ (n ^ 2) :=
          pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
        calc
          ‖q‖ ^ (((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j).toNat * ‖1 - q ^ m‖
            ≤ ‖q‖ ^ (n ^ 2) * 2 := mul_le_mul hqle h1m (norm_nonneg _) (by positivity)
          _ = 2 * ‖q‖ ^ (n ^ 2) := mul_comm _ _
      calc
        ∑ j ∈ Finset.Ioo (-(m : ℤ)) (m : ℤ),
            ‖(-1 : ℂ) ^ j * q ^ (((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j) * (1 - q ^ m)‖
          ≤ ∑ _j ∈ Finset.Ioo (-(m : ℤ)) (m : ℤ), (2 * ‖q‖ ^ (n ^ 2)) :=
            Finset.sum_le_sum hterm
        _ ≤ (2 * (n : ℝ) + 1) * (2 * ‖q‖ ^ (n ^ 2)) := by
            rw [Finset.sum_const, Int.card_Ioo, nsmul_eq_mul]
            have hc : ((m : ℤ) - -(m : ℤ) - 1).toNat = 2 * n + 1 := by omega
            rw [hc]; push_cast; rfl
        _ ≤ (3 * (2 : ℝ) ^ n) * (2 * ‖q‖ ^ (n ^ 2)) := by
            gcongr; exact two_mul_add_one_le_three_mul_two_pow n
        _ ≤ 12 * (‖q‖ ^ (n ^ 2) * (2 : ℝ) ^ n) := by
            have : 0 ≤ ‖q‖ ^ (n ^ 2) * (2 : ℝ) ^ n := by positivity
            linarith
    have hterm_eq : ∀ n : ℕ,
        (qPochhammer (-1) q (n + 1) * q ^ ((n + 1 + 1).choose 2) / qPochhammer (-q) q (n + 1)) *
          Andrews86.andrewsA' 1 0 q (n + 1) =
        2 * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1))) -
          2 * ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            (-1 : ℂ) ^ j *
              q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
              (1 - q ^ (n + 1)) := by
      intro n
      set m := n + 1
      have hm : 1 ≤ m := Nat.succ_pos n
      have hratio : qPochhammer (-1) q m / qPochhammer (-q) q m = 2 / (1 + q ^ m) := by
        rw [show m = n + 1 from rfl, qPochhammer_succ_left (-1) q n,
          qPochhammer_succ_right (-q) q n, show (1 : ℂ) - (-1) = 2 by norm_num,
          show (-1 : ℂ) * q = -q by ring,
          show (1 : ℂ) - (-q) * q ^ n = 1 + q ^ (n + 1) by rw [pow_succ']; ring]
        have hne1 := qPochhammer_ne_zero (fun k _ ↦ hmq k) (n := n)
        have hne2 := h1pqk (n + 1) hm
        field_simp [hne1, hne2]
      rw [Andrews86.andrewsA', one_pow, one_mul, (hecke_A_b0 hqne hq1).1 m hm]
      have hq1 : q ^ ((m + 1).choose 2) * q ^ (m ^ 2) * q ^ (-(m.choose 2 : ℤ)) =
          q ^ (m ^ 2 + m) := by
        rw [← pow_add, ← zpow_natCast q ((m + 1).choose 2 + m ^ 2),
          ← zpow_natCast q (m ^ 2 + m), ← zpow_add₀ hqne]
        congr 1
        have hch : (m + 1).choose 2 = m.choose 2 + m := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
        rw [hch]; push_cast; ring
      have hq2 : q ^ ((m + 1).choose 2) * q ^ (m ^ 2) * q ^ (m ^ 2 - m) =
          q ^ (m * (5 * m - 1) / 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have hch := two_mul_choose_two_succ m
        have hle : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
        obtain ⟨u, hu⟩ := two_dvd_mul_five_sub_one m
        have hdiv : m * (5 * m - 1) / 2 = u := by omega
        rw [hdiv]
        have h5 : m * (5 * m - 1) = 5 * m ^ 2 - m := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← mul_assoc, mul_comm m 5, mul_assoc, ← sq]
        have hle5 : m ≤ 5 * m ^ 2 := by nlinarith
        have hu' : 2 * u + m = 5 * m ^ 2 := by omega
        have hsum_eq : 2 * ((m + 1).choose 2 + m ^ 2 + (m ^ 2 - m)) + m = 5 * m ^ 2 := by
          have h1 : 2 * (m ^ 2 - m) + 2 * m = 2 * m ^ 2 := by omega
          nlinarith
        omega
      have hne_1pq : 1 + q ^ m ≠ 0 := h1pqk m hm
      have hdiff : 1 - q ^ (2 * m) = (1 + q ^ m) * (1 - q ^ m) := by
        rw [show 2 * m = m + m by omega, pow_add]; ring
      have hpre_rw : qPochhammer (-1) q m * q ^ ((m + 1).choose 2) / qPochhammer (-q) q m =
          (2 / (1 + q ^ m)) * q ^ ((m + 1).choose 2) := by
        rw [← hratio]; ring
      rw [hpre_rw, mul_sub, mul_sub]
      refine congrArg₂ (· - ·) ?_ ?_
      · calc
          2 / (1 + q ^ m) * q ^ (m + 1).choose 2 *
              (q ^ (m ^ 2) * ((-1 : ℂ) ^ m * q ^ (-(m.choose 2 : ℤ)) * (1 + q ^ m)))
            = 2 * (-1 : ℂ) ^ m *
                (q ^ ((m + 1).choose 2) * q ^ (m ^ 2) * q ^ (-(m.choose 2 : ℤ))) *
                ((1 + q ^ m) / (1 + q ^ m)) := by ring
          _ = 2 * ((-1 : ℂ) ^ m * q ^ (m ^ 2 + m)) := by
              rw [hq1, div_self hne_1pq]; ring
      · simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hdiff]
        have hexp : q ^ ((m + 1).choose 2) * q ^ (m ^ 2) * q ^ (m ^ 2 - m) * q ^ hExp j =
            q ^ (((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j) := by
          rw [hq2, ← zpow_natCast q (m * (5 * m - 1) / 2), ← zpow_add₀ hqne]
        calc
          2 / (1 + q ^ m) * q ^ (m + 1).choose 2 *
              (q ^ (m ^ 2) * (q ^ (m ^ 2 - m) * ((1 + q ^ m) * (1 - q ^ m)) *
                ((-1 : ℂ) ^ j * q ^ hExp j)))
            = 2 * ((-1 : ℂ) ^ j *
                (q ^ ((m + 1).choose 2) * q ^ (m ^ 2) * q ^ (m ^ 2 - m) * q ^ hExp j) *
                (1 - q ^ m)) * ((1 + q ^ m) / (1 + q ^ m)) := by ring
          _ = 2 * ((-1 : ℂ) ^ j * q ^ (((m * (5 * m - 1) / 2 : ℕ) : ℤ) + hExp j) *
                (1 - q ^ m)) := by rw [hexp, div_self hne_1pq, mul_one]
    have hsum_all : Summable (fun n : ℕ ↦
        (qPochhammer (-1) q n * q ^ ((n + 1).choose 2) / qPochhammer (-q) q n) *
          Andrews86.andrewsA' 1 0 q n) := by
      rw [← summable_nat_add_iff 1]
      simp_rw [hterm_eq]
      exact (hsum_f.mul_left 2).sub (hsum_g.mul_left 2)
    rw [hsum_all.tsum_eq_zero_add]
    have hch0 : (0 + 1).choose 2 = 0 := by decide
    rw [qPochhammer_zero, qPochhammer_zero, hch0, pow_zero, mul_one, div_one,
      show Andrews86.andrewsA' 1 0 q 0 = 1 by simp [Andrews86.andrewsA', Andrews86.andrewsA],
      mul_one]
    simp_rw [hterm_eq]
    rw [(hsum_f.mul_left 2).tsum_sub (hsum_g.mul_left 2), tsum_mul_left, tsum_mul_left]
    ring
  · -- (A2)
    rw [hred.2.2.2.2.2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Andrews86.andrewsA', (hecke_A_b0 hqne hq1).2 n]
    have hexp : q ^ ((n + 1).choose 2) * q ^ n * q ^ (n ^ 2) * q ^ (n ^ 2) =
        q ^ (n * (5 * n + 3) / 2) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      have hch := two_mul_choose_two_succ n
      have h2dvd : 2 ∣ n * (5 * n + 3) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (5 * (k + k) + 3), by ring⟩
        · exact ⟨(2 * k + 1) * (5 * k + 4), by ring⟩
      obtain ⟨u, hu⟩ := h2dvd
      have hdiv : n * (5 * n + 3) / 2 = u := by omega
      rw [hdiv]
      nlinarith
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hqpow : q ^ ((n + 1).choose 2) * q ^ n * q ^ (n ^ 2) * q ^ (n ^ 2) * q ^ hExp j =
        q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) + hExp j) := by
      rw [hexp, ← zpow_natCast q (n * (5 * n + 3) / 2), ← zpow_add₀ hqne]
    calc
      (1 - q) * (q ^ (n + 1).choose 2 *
          (q ^ n * q ^ (n ^ 2) * (q ^ (n ^ 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) *
            ((-1 : ℂ) ^ j * q ^ hExp j))))
        = (-1 : ℂ) ^ j *
            (q ^ ((n + 1).choose 2) * q ^ n * q ^ (n ^ 2) * q ^ (n ^ 2) * q ^ hExp j) *
            (1 - q ^ (2 * n + 1)) * ((1 - q) / (1 - q)) := by ring
      _ = (-1 : ℂ) ^ j * q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) + hExp j) *
            (1 - q ^ (2 * n + 1)) := by rw [hqpow, div_self h1q, mul_one]

/-! ### Row 8.11.9: Andrews' (A3) and (A4) (`p7:thm:a3a4`) -/

/-- **Theorem 8.11.9** (`p7:thm:a3a4`). Andrews' Hecke-type double-sum identities (A3) and (A4)
for `φ₀(q)` and `φ₁(q)`. -/
theorem A3_A4 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (phi0 q =
      (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (6 * n + 3))) ∧
    (phi1 q =
      q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (2 * n + 1))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hQ0 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; positivity
  have hQne : q ^ 2 ≠ 0 := pow_ne_zero 2 hqne
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have h1q : 1 - q ≠ 0 := by
    intro h
    have : ‖q‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have h1pq : 1 + q ≠ 0 := by
    intro h
    have : ‖q‖ = 1 := by
      have : q = -1 := by linear_combination h
      rw [this, norm_neg, norm_one]
    linarith
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    intro h
    have : ‖q ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have h1pq_odd : ∀ k : ℕ, 1 + q ^ (2 * k + 1) ≠ 0 := by
    intro k h
    have h1 : ‖q ^ (2 * k + 1)‖ = 1 := by
      have : q ^ (2 * k + 1) = -1 := by linear_combination h
      rw [this, norm_neg, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q‖ ^ (2 * k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    linarith
  have hQ_sq_hExp : ∀ j : ℤ, (q ^ 2) ^ hExp j = q ^ (-3 * j ^ 2 - j) := by
    intro j
    rw [← zpow_natCast q 2, ← zpow_mul]
    congr 1
    have h := two_mul_hExp j
    linear_combination h
  have h2ch : ∀ n : ℕ, 2 * n.choose 2 + n = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring_nf at ih ⊢; omega
  let W : ℕ → ℂ := fun m ↦
    ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (-1 : ℂ) ^ j * q ^ (-3 * j ^ 2 - j)
  have hW_Ioo : ∀ m : ℕ,
      ∑ j ∈ Finset.Ioo (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), (-1 : ℂ) ^ j * (q ^ 2) ^ hExp j =
        W m := by
    intro m
    have hset : Finset.Ioo (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      ext j; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
    rw [hset]
    apply Finset.sum_congr rfl
    intro j _; rw [hQ_sq_hExp j]
  have hW_Icc : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (-1 : ℂ) ^ j * (q ^ 2) ^ hExp j = W m := by
    intro m
    apply Finset.sum_congr rfl
    intro j _; rw [hQ_sq_hExp j]
  have hW_step : ∀ n : ℕ,
      W (n + 1) = W n +
        (-1 : ℂ) ^ (n + 1) * q ^ (-3 * ((n + 1 : ℕ) : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ)) *
          (1 + q ^ (2 * (n + 1))) := by
    intro n
    set m := n + 1
    have hsplit : Finset.Icc (-(m : ℤ)) (m : ℤ) =
        insert (m : ℤ) (insert (-(m : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [W]
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    rw [neg_one_zpow_neg (m : ℤ), zpow_natCast (-1 : ℂ) m]
    have hneg_exp : q ^ (-3 * (-(m : ℤ)) ^ 2 - -(m : ℤ)) =
        q ^ (-3 * (m : ℤ) ^ 2 - (m : ℤ)) * q ^ (2 * m) := by
      rw [← zpow_natCast q (2 * m), ← zpow_add₀ hqne]
      congr 1; push_cast; ring
    rw [hneg_exp]
    ring
  have ha1 : ∀ k : ℕ, (1 : ℂ) * (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h; rw [one_mul] at h
    have h1 : ‖(q ^ 2) ^ (k + 1)‖ = 1 := by rw [h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q ^ 2‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hQ1 (Nat.succ_ne_zero k)
    linarith
  have haQ : ∀ k : ℕ, q ^ 2 * (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h
    have h1 : ‖q ^ 2 * (q ^ 2) ^ (k + 1)‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_pow (q ^ 2)] at h1
    have hlt : ‖q ^ 2‖ * ‖q ^ 2‖ ^ (k + 1) < 1 := by
      calc
        ‖q ^ 2‖ * ‖q ^ 2‖ ^ (k + 1) ≤ ‖q ^ 2‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hQ1.le
        _ = ‖q ^ 2‖ := mul_one _
        _ < 1 := hQ1
    linarith
  have hb0 : ∀ k : ℕ, (0 : ℂ) * (q ^ 2) ^ (k + 1) ≠ 1 := by intro k; simp
  have hmq_odd : ∀ k : ℕ, (-q) * (q ^ 2) ^ k ≠ 1 := by
    intro k h
    have h1 : q * (q ^ 2) ^ k = q ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ']
    exact h1pq_odd k (by linear_combination -h - h1)
  have hmq3_odd : ∀ k : ℕ, (-q ^ 3) * (q ^ 2) ^ k ≠ 1 := by
    intro k h
    have h1 : 1 + q ^ (2 * (k + 1) + 1) = 0 := by
      have hp : q ^ 3 * (q ^ 2) ^ k = q ^ (2 * (k + 1) + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      linear_combination -h - hp
    exact h1pq_odd (k + 1) h1
  constructor
  · -- (A3)
    have hbp : BaileyPairBase 1 (q ^ 2) (Andrews86.andrewsA' 1 0 (q ^ 2)) (fun _ ↦ 1) := by
      have h := Andrews86.thm_four hQne hQ1 one_ne_zero ha1 hb0
      have hB : Andrews86.andrewsB' 0 (q ^ 2) = fun _ ↦ (1 : ℂ) := by
        funext n; simp [Andrews86.andrewsB', qPochhammer_zero_left]
      rwa [hB] at h
    have hgrowth : ∃ C R : ℝ, ∀ n : ℕ,
        ‖Andrews86.andrewsA' 1 0 (q ^ 2) n‖ ≤ C * R ^ n ∧ ‖(1 : ℂ)‖ ≤ C * R ^ n := by
      refine ⟨6, 2, fun n ↦ ⟨norm_andrewsA'_one_le hQne hQ1 n, ?_⟩⟩
      rw [norm_one]; have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
    have harg : (1 : ℂ) * q ^ 2 / (-q) = -q := by field_simp [hqne]
    have hdenρ : ∀ n : ℕ, qPochhammer ((1 : ℂ) * q ^ 2 / (-q)) (q ^ 2) n ≠ 0 := by
      intro n; rw [harg]; exact qPochhammer_ne_zero (fun k _ ↦ hmq_odd k)
    have hrho : ∀ n : ℕ, rhoCoeff 1 (q ^ 2) (-q) n = qPochhammer (-q) (q ^ 2) n * q ^ (n ^ 2) := by
      intro n
      simp only [rhoCoeff, harg]
      rw [← pow_mul, neg_pow q n]
      calc
        qPochhammer (-q) (q ^ 2) n * (-1 : ℂ) ^ n * q ^ (2 * n.choose 2) *
            ((-1 : ℂ) ^ n * q ^ n)
          = qPochhammer (-q) (q ^ 2) n * (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) *
              (q ^ (2 * n.choose 2) * q ^ n) := by ring
        _ = qPochhammer (-q) (q ^ 2) n * q ^ (n ^ 2) := by
            rw [← mul_pow, ← pow_add, h2ch n]; norm_num
    have hres := baileyLemma_rho (a := 1) (Q := q ^ 2) (ρ := -q) hQ0 hQ1 ha1
      (neg_ne_zero.mpr hqne) hdenρ hbp hgrowth
    have hLHS : ∑' n : ℕ, rhoCoeff 1 (q ^ 2) (-q) n * (1 : ℂ) = phi0 q := by
      unfold phi0
      refine tsum_congr fun n ↦ ?_
      rw [hrho n]; ring
    have hRHS_sum : ∑' n : ℕ,
        (rhoCoeff 1 (q ^ 2) (-q) n / qPochhammer ((1 : ℂ) * q ^ 2 / (-q)) (q ^ 2) n) *
          Andrews86.andrewsA' 1 0 (q ^ 2) n =
        ∑' n : ℕ, q ^ (n ^ 2) * Andrews86.andrewsA' 1 0 (q ^ 2) n := by
      refine tsum_congr fun n ↦ ?_
      rw [hrho n, harg, mul_div_cancel_left₀ _ (qPochhammer_ne_zero (fun k _ ↦ hmq_odd k))]
    rw [hLHS, hRHS_sum, harg, one_mul] at hres
    rw [hres]
    refine congrArg ((qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) * ·) ?_
    -- Compare the two brackets
    have hW_norm_le : ∀ m : ℕ, ‖W m * q ^ (5 * m ^ 2 + 2 * m)‖ ≤
        (3 * (2 : ℝ) ^ m) * ‖q‖ ^ (2 * m ^ 2) := by
      intro m
      have hrew : W m * q ^ (5 * m ^ 2 + 2 * m) =
          ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            (-1 : ℂ) ^ j * q ^ (5 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 3 * j ^ 2 - j) := by
        dsimp only [W]; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc, ← zpow_natCast q (5 * m ^ 2 + 2 * m), ← zpow_add₀ hqne]
        congr 2; push_cast; ring
      rw [hrew]
      refine (norm_sum_le _ _).trans ?_
      have ht : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          ‖(-1 : ℂ) ^ j * q ^ (5 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 3 * j ^ 2 - j)‖ ≤
            ‖q‖ ^ (2 * m ^ 2) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have hsq : j ^ 2 ≤ (m : ℤ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (Int.natCast_nonneg m)]; exact abs_le.mpr hj)
        have hge : ((2 * m ^ 2 : ℕ) : ℤ) ≤ 5 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 3 * j ^ 2 - j := by
          push_cast; nlinarith
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          show (5 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 3 * j ^ 2 - j) =
            (((5 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 3 * j ^ 2 - j).toNat : ℕ) : ℤ) by omega,
          zpow_natCast, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
      calc
        ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            ‖(-1 : ℂ) ^ j * q ^ (5 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 3 * j ^ 2 - j)‖
          ≤ ∑ _j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ‖q‖ ^ (2 * m ^ 2) := Finset.sum_le_sum ht
        _ = (2 * (m : ℝ) + 1) * ‖q‖ ^ (2 * m ^ 2) := by
            rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            have hc : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
            rw [hc]; push_cast; rfl
        _ ≤ (3 * (2 : ℝ) ^ m) * ‖q‖ ^ (2 * m ^ 2) := by
            gcongr; exact two_mul_add_one_le_three_mul_two_pow m
    have hsum_A : Summable (fun m : ℕ ↦ W m * q ^ (5 * m ^ 2 + 2 * m)) := by
      have hdom : Summable (fun m : ℕ ↦ (3 : ℝ) * (‖q ^ 2‖ ^ (m ^ 2) * (2 : ℝ) ^ m)) :=
        (summable_gaussian_sq (norm_nonneg _) hQ1 (by norm_num)).mul_left 3
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom)
      have h := hW_norm_le m
      rw [norm_pow, ← pow_mul]
      linarith
    have hsum_B : Summable (fun m : ℕ ↦ W m * q ^ (5 * (m + 1) ^ 2 - 2 * (m + 1))) := by
      have hdom : Summable (fun m : ℕ ↦ (3 : ℝ) * (‖q ^ 2‖ ^ (m ^ 2) * (2 : ℝ) ^ m)) :=
        (summable_gaussian_sq (norm_nonneg _) hQ1 (by norm_num)).mul_left 3
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom)
      have hrew : W m * q ^ (5 * (m + 1) ^ 2 - 2 * (m + 1)) =
          (W m * q ^ (5 * m ^ 2 + 2 * m)) * q ^ (6 * m + 3) := by
        rw [mul_assoc, ← pow_add]
        congr 2; have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        omega
      rw [hrew, norm_mul, norm_pow]
      have h1 : ‖q‖ ^ (6 * m + 3) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      have h2 := hW_norm_le m
      rw [norm_pow, ← pow_mul]
      calc
        ‖W m * q ^ (5 * m ^ 2 + 2 * m)‖ * ‖q‖ ^ (6 * m + 3)
          ≤ ‖W m * q ^ (5 * m ^ 2 + 2 * m)‖ * 1 := by gcongr
        _ = ‖W m * q ^ (5 * m ^ 2 + 2 * m)‖ := mul_one _
        _ ≤ 3 * (‖q‖ ^ (2 * m ^ 2) * (2 : ℝ) ^ m) := by linarith
    have hterm_succ : ∀ n : ℕ,
        q ^ ((n + 1) ^ 2) * Andrews86.andrewsA' 1 0 (q ^ 2) (n + 1) =
        W (n + 1) * q ^ (5 * (n + 1) ^ 2 + 2 * (n + 1)) -
          W n * q ^ (5 * (n + 1) ^ 2 - 2 * (n + 1)) := by
      intro n
      set m := n + 1
      have hm : 1 ≤ m := Nat.succ_pos n
      rw [Andrews86.andrewsA', one_pow, one_mul, (hecke_A_b0 hQne hQ1).1 m hm, hW_Ioo n,
        hW_step n]
      have hq_t1 : q ^ (m ^ 2) * (q ^ 2) ^ (m ^ 2) * (q ^ 2) ^ (-(m.choose 2 : ℤ)) =
          q ^ (2 * m ^ 2 + m) := by
        rw [← pow_mul, ← pow_add, ← zpow_natCast q (m ^ 2 + 2 * m ^ 2),
          ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hqne, ← zpow_natCast q (2 * m ^ 2 + m)]
        congr 1
        have hch : 2 * m.choose 2 = m ^ 2 - m := by
          have := h2ch m; omega
        have hle : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
        have hchZ : 2 * (m.choose 2 : ℤ) = (m : ℤ) ^ 2 - (m : ℤ) := by
          have h1 : ((m ^ 2 - m : ℕ) : ℤ) = (m : ℤ) ^ 2 - (m : ℤ) := by
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [← h1]; exact_mod_cast hch
        push_cast; linarith
      have hq_t2 : q ^ (m ^ 2) * (q ^ 2) ^ (m ^ 2) * (q ^ 2) ^ (m ^ 2 - m) =
          q ^ (5 * m ^ 2 - 2 * m) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have hle : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
        omega
      have hq_t3 : q ^ (5 * m ^ 2 - 2 * m) * (q ^ 2) ^ (2 * m) = q ^ (5 * m ^ 2 + 2 * m) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have : 2 * m ≤ 5 * m ^ 2 := by nlinarith
        omega
      have hq_t4 : q ^ (-3 * (m : ℤ) ^ 2 - (m : ℤ)) * q ^ (5 * m ^ 2 + 2 * m) =
          q ^ (2 * m ^ 2 + m) := by
        rw [← zpow_natCast q (5 * m ^ 2 + 2 * m), ← zpow_natCast q (2 * m ^ 2 + m),
          ← zpow_add₀ hqne]
        congr 1; push_cast; ring
      calc
        q ^ (m ^ 2) * ((q ^ 2) ^ (m ^ 2) *
            ((-1 : ℂ) ^ m * (q ^ 2) ^ (-(m.choose 2 : ℤ)) * (1 + (q ^ 2) ^ m) -
              (q ^ 2) ^ (m ^ 2 - m) * (1 - (q ^ 2) ^ (2 * m)) * W n))
          = (-1 : ℂ) ^ m * (q ^ (m ^ 2) * (q ^ 2) ^ (m ^ 2) * (q ^ 2) ^ (-(m.choose 2 : ℤ))) *
              (1 + q ^ (2 * m)) -
            (q ^ (m ^ 2) * (q ^ 2) ^ (m ^ 2) * (q ^ 2) ^ (m ^ 2 - m)) *
              (1 - (q ^ 2) ^ (2 * m)) * W n := by rw [← pow_mul]; ring
        _ = (-1 : ℂ) ^ m * q ^ (2 * m ^ 2 + m) * (1 + q ^ (2 * m)) -
              (q ^ (5 * m ^ 2 - 2 * m) - q ^ (5 * m ^ 2 - 2 * m) * (q ^ 2) ^ (2 * m)) * W n := by
            rw [hq_t1, hq_t2]; ring
        _ = (-1 : ℂ) ^ m * (q ^ (-3 * (m : ℤ) ^ 2 - (m : ℤ)) * q ^ (5 * m ^ 2 + 2 * m)) *
              (1 + q ^ (2 * m)) +
            W n * q ^ (5 * m ^ 2 + 2 * m) - W n * q ^ (5 * m ^ 2 - 2 * m) := by
            rw [hq_t3, hq_t4]; ring
        _ = (W n + (-1 : ℂ) ^ m * q ^ (-3 * (m : ℤ) ^ 2 - (m : ℤ)) * (1 + q ^ (2 * m))) *
              q ^ (5 * m ^ 2 + 2 * m) - W n * q ^ (5 * m ^ 2 - 2 * m) := by ring
    have hsum_L : Summable (fun n : ℕ ↦ q ^ (n ^ 2) * Andrews86.andrewsA' 1 0 (q ^ 2) n) := by
      rw [← summable_nat_add_iff 1]
      simp_rw [hterm_succ]
      exact ((summable_nat_add_iff 1).mpr hsum_A).sub hsum_B
    rw [hsum_L.tsum_eq_zero_add]
    simp_rw [hterm_succ]
    rw [((summable_nat_add_iff 1).mpr hsum_A).tsum_sub hsum_B]
    have h0_val : q ^ (0 ^ 2) * Andrews86.andrewsA' 1 0 (q ^ 2) 0 = W 0 * q ^ (5 * 0 ^ 2 + 2 * 0) := by
      simp [Andrews86.andrewsA', Andrews86.andrewsA, W]
    have hRHS_rew : ∑' n : ℕ,
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) *
            (1 - q ^ (6 * n + 3)) =
        ∑' m : ℕ, (W m * q ^ (5 * m ^ 2 + 2 * m) -
          W m * q ^ (5 * (m + 1) ^ 2 - 2 * (m + 1))) := by
      refine tsum_congr fun m ↦ ?_
      dsimp only [W]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hexp1 : q ^ (-3 * j ^ 2 - j) * q ^ (5 * m ^ 2 + 2 * m) =
          q ^ (5 * (m : ℤ) ^ 2 + 2 * m - 3 * j ^ 2 - j) := by
        rw [← zpow_natCast q (5 * m ^ 2 + 2 * m), ← zpow_add₀ hqne]
        congr 1; push_cast; ring
      have hexp2 : q ^ (-3 * j ^ 2 - j) * q ^ (5 * (m + 1) ^ 2 - 2 * (m + 1)) =
          q ^ (5 * (m : ℤ) ^ 2 + 2 * m - 3 * j ^ 2 - j) * q ^ (6 * m + 3) := by
        rw [← hexp1, mul_assoc, ← pow_add]
        congr 2; have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        omega
      calc
        (-1 : ℂ) ^ j * q ^ (5 * (m : ℤ) ^ 2 + 2 * m - 3 * j ^ 2 - j) * (1 - q ^ (6 * m + 3))
          = (-1 : ℂ) ^ j * q ^ (5 * (m : ℤ) ^ 2 + 2 * m - 3 * j ^ 2 - j) -
            (-1 : ℂ) ^ j * (q ^ (5 * (m : ℤ) ^ 2 + 2 * m - 3 * j ^ 2 - j) * q ^ (6 * m + 3)) := by
            ring
        _ = (-1 : ℂ) ^ j * q ^ (-3 * j ^ 2 - j) * q ^ (5 * m ^ 2 + 2 * m) -
            (-1 : ℂ) ^ j * q ^ (-3 * j ^ 2 - j) * q ^ (5 * (m + 1) ^ 2 - 2 * (m + 1)) := by
            rw [← hexp2, ← hexp1]; ring
    rw [hRHS_rew, hsum_A.tsum_sub hsum_B, hsum_A.tsum_eq_zero_add, h0_val]
    ring
  · -- (A4)
    have hbp : BaileyPairBase (q ^ 2) (q ^ 2) (Andrews86.andrewsA' (q ^ 2) 0 (q ^ 2)) (fun _ ↦ 1) := by
      have h := Andrews86.thm_four hQne hQ1 hQne haQ hb0
      have hB : Andrews86.andrewsB' 0 (q ^ 2) = fun _ ↦ (1 : ℂ) := by
        funext n; simp [Andrews86.andrewsB', qPochhammer_zero_left]
      rwa [hB] at h
    have h1q2_pos : 0 < ‖1 - q ^ 2‖ := norm_pos_iff.mpr h1q2
    have hgrowth : ∃ C R : ℝ, ∀ n : ℕ,
        ‖Andrews86.andrewsA' (q ^ 2) 0 (q ^ 2) n‖ ≤ C * R ^ n ∧ ‖(1 : ℂ)‖ ≤ C * R ^ n := by
      refine ⟨max (6 / ‖1 - q ^ 2‖) 1, 2, fun n ↦ ⟨?_, ?_⟩⟩
      · exact (norm_andrewsA'_q_le hQne hQ1 n).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [norm_one]
        have h1 : (1 : ℝ) ≤ max (6 / ‖1 - q ^ 2‖) 1 := le_max_right _ _
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
    have harg : q ^ 2 * q ^ 2 / (-q) = -q ^ 3 := by field_simp [hqne]
    have hdenρ : ∀ n : ℕ, qPochhammer (q ^ 2 * q ^ 2 / (-q)) (q ^ 2) n ≠ 0 := by
      intro n; rw [harg]; exact qPochhammer_ne_zero (fun k _ ↦ hmq3_odd k)
    have hrho : ∀ n : ℕ,
        rhoCoeff (q ^ 2) (q ^ 2) (-q) n = qPochhammer (-q) (q ^ 2) n * q ^ (n ^ 2 + 2 * n) := by
      intro n
      simp only [rhoCoeff, harg]
      rw [← pow_mul, neg_pow (q ^ 3) n, ← pow_mul]
      calc
        qPochhammer (-q) (q ^ 2) n * (-1 : ℂ) ^ n * q ^ (2 * n.choose 2) *
            ((-1 : ℂ) ^ n * q ^ (3 * n))
          = qPochhammer (-q) (q ^ 2) n * (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) *
              (q ^ (2 * n.choose 2) * q ^ (3 * n)) := by ring
        _ = qPochhammer (-q) (q ^ 2) n * q ^ (n ^ 2 + 2 * n) := by
            rw [← mul_pow, ← pow_add, show 2 * n.choose 2 + 3 * n = (2 * n.choose 2 + n) + 2 * n by
              ring, h2ch n]; norm_num
    have hres := baileyLemma_rho (a := q ^ 2) (Q := q ^ 2) (ρ := -q) hQ0 hQ1 haQ
      (neg_ne_zero.mpr hqne) hdenρ hbp hgrowth
    have hLHS : q * ∑' n : ℕ, rhoCoeff (q ^ 2) (q ^ 2) (-q) n * (1 : ℂ) = phi1 q := by
      rw [← tsum_mul_left]
      unfold phi1
      refine tsum_congr fun n ↦ ?_
      rw [hrho n, mul_one, mul_comm (qPochhammer _ _ _), ← mul_assoc, ← pow_succ',
        show n ^ 2 + 2 * n + 1 = (n + 1) ^ 2 by ring]
    have hpre_eq : qPochhammerInf (-q ^ 3) (q ^ 2) / qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2) =
        (1 - q) * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) := by
      have hs1 := qPochhammerInf_shift (-q) hQ1
      have hs2 := qPochhammerInf_shift (q ^ 2) hQ1
      rw [show -q * q ^ 2 = -q ^ 3 by ring, show (1 : ℂ) - (-q) = 1 + q by ring] at hs1
      have hne1 : qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2) ≠ 0 := by
        apply qPochhammerInf_ne_zero hQ1
        intro k; rw [mul_assoc, ← pow_succ']; exact haQ k
      rw [hs1, hs2]
      have hdiff : 1 - q ^ 2 = (1 + q) * (1 - q) := by ring
      rw [hdiff]
      field_simp [h1pq, h1q, hne1]
    have hmul := congrArg (q * ·) hres
    rw [hLHS, harg, hpre_eq] at hmul
    rw [hmul]
    have hpull : q * ((1 - q) * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ, (rhoCoeff (q ^ 2) (q ^ 2) (-q) n / qPochhammer (-q ^ 3) (q ^ 2) n) *
          Andrews86.andrewsA' (q ^ 2) 0 (q ^ 2) n) =
        q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
          ∑' n : ℕ, (1 - q) * ((rhoCoeff (q ^ 2) (q ^ 2) (-q) n / qPochhammer (-q ^ 3) (q ^ 2) n) *
            Andrews86.andrewsA' (q ^ 2) 0 (q ^ 2) n) := by
      rw [tsum_mul_left]; ring
    rw [hpull]
    refine congrArg
      ((q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2))) * ·)
      (tsum_congr fun n ↦ ?_)
    have hratio : qPochhammer (-q) (q ^ 2) n / qPochhammer (-q ^ 3) (q ^ 2) n =
        (1 + q) / (1 + q ^ (2 * n + 1)) := by
      have h1 := qPochhammer_succ_left (-q) (q ^ 2) n
      have h2 := qPochhammer_succ_right (-q) (q ^ 2) n
      rw [show -q * q ^ 2 = -q ^ 3 by ring, show (1 : ℂ) - (-q) = 1 + q by ring] at h1
      rw [show (1 : ℂ) - (-q) * (q ^ 2) ^ n = 1 + q ^ (2 * n + 1) by
        rw [← pow_mul, neg_mul, sub_neg_eq_add, ← pow_succ']] at h2
      have heq : (1 + q) * qPochhammer (-q ^ 3) (q ^ 2) n =
          qPochhammer (-q) (q ^ 2) n * (1 + q ^ (2 * n + 1)) := h1.symm.trans h2
      have hne1 := qPochhammer_ne_zero (fun k _ ↦ hmq3_odd k) (n := n)
      have hne2 := h1pq_odd n
      field_simp [hne1, hne2]
      linear_combination heq.symm
    rw [hrho n, Andrews86.andrewsA', (hecke_A_b0 hQne hQ1).2 n, hW_Icc n]
    have hrat_simp : (1 - q) * ((1 + q) / (1 + q ^ (2 * n + 1))) *
        ((1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2)) = 1 - q ^ (2 * n + 1) := by
      have hdiff1 : 1 - (q ^ 2) ^ (2 * n + 1) = (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 1)) := by
        rw [← pow_mul, mul_comm 2, pow_mul, sq]; ring
      have hdiff2 : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
      rw [hdiff1, hdiff2]
      have hne1 := h1pq_odd n
      field_simp [h1q, h1pq, hne1]
    have hexp : q ^ (n ^ 2 + 2 * n) * (q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) * (q ^ 2) ^ (n ^ 2) =
        q ^ (5 * n ^ 2 + 4 * n) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; ring
    have hW_rew : q ^ (5 * n ^ 2 + 4 * n) * (1 - q ^ (2 * n + 1)) * W n =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) *
            (1 - q ^ (2 * n + 1)) := by
      dsimp only [W]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hp : q ^ (5 * n ^ 2 + 4 * n) * q ^ (-3 * j ^ 2 - j) =
          q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) := by
        rw [← zpow_natCast q (5 * n ^ 2 + 4 * n), ← zpow_add₀ hqne]
        congr 1; push_cast; ring
      calc
        q ^ (5 * n ^ 2 + 4 * n) * (1 - q ^ (2 * n + 1)) * ((-1 : ℂ) ^ j * q ^ (-3 * j ^ 2 - j))
          = (-1 : ℂ) ^ j * (q ^ (5 * n ^ 2 + 4 * n) * q ^ (-3 * j ^ 2 - j)) *
              (1 - q ^ (2 * n + 1)) := by ring
        _ = (-1 : ℂ) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (2 * n + 1)) := by rw [hp]
    rw [← hW_rew]
    calc
      (1 - q) * (qPochhammer (-q) (q ^ 2) n * q ^ (n ^ 2 + 2 * n) / qPochhammer (-q ^ 3) (q ^ 2) n *
          ((q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) *
            ((q ^ 2) ^ (n ^ 2) * ((1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2)) * W n)))
        = ((1 - q) * (qPochhammer (-q) (q ^ 2) n / qPochhammer (-q ^ 3) (q ^ 2) n) *
            ((1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2))) *
          (q ^ (n ^ 2 + 2 * n) * (q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) * (q ^ 2) ^ (n ^ 2)) * W n := by
            ring
      _ = q ^ (5 * n ^ 2 + 4 * n) * (1 - q ^ (2 * n + 1)) * W n := by
            rw [hratio, hrat_simp, hexp]; ring

end Fifth

end MockTheta.BaileyChain

namespace MockTheta.FifthOrder.Fifth

open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (psi0 psi1 phi0 phi1)

/-! ### Row 8.11.1: `FifthOrder`'s four Hecke-type forms (`p7:thm:a1a4`, `p5:thm:hecke-psiphi`) -/

/-- **Theorem 8.11.1 (A1)** (`p7:thm:a1a4`, `p5:thm:hecke-psiphi`).
Andrews' Hecke-type double-sum identity `(A1)` for `ψ₀(q)`. -/
theorem hecke_psi0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    1 + 2 * psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        (1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
                (1 - q ^ (n + 1))) := by
  have h := (MockTheta.BaileyChain.Fifth.A1_A2 hq0 hq1).1
  simpa only [MockTheta.BaileyChain.Fifth.hExp, sub_eq_add_neg] using h

/-- **Theorem 8.11.1 (A2)** (`p7:thm:a1a4`, `p5:thm:hecke-psiphi`).
Andrews' Hecke-type double-sum identity `(A2)` for `ψ₁(q)`. -/
theorem hecke_psi1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psi1 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
              (1 - q ^ (2 * n + 1)) := by
  have h := (MockTheta.BaileyChain.Fifth.A1_A2 hq0 hq1).2
  simpa only [MockTheta.BaileyChain.Fifth.hExp, sub_eq_add_neg] using h

/-- **Theorem 8.11.1 (A3)** (`p7:thm:a1a4`, `p5:thm:hecke-psiphi`).
Andrews' Hecke-type double-sum identity `(A3)` for `φ₀(q)`. -/
theorem hecke_phi0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    phi0 q =
      (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (6 * n + 3)) :=
  (MockTheta.BaileyChain.Fifth.A3_A4 hq0 hq1).1

/-- **Theorem 8.11.1 (A4)** (`p7:thm:a1a4`, `p5:thm:hecke-psiphi`).
Andrews' Hecke-type double-sum identity `(A4)` for `φ₁(q)`. -/
theorem hecke_phi1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    phi1 q =
      q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (2 * n + 1)) :=
  (MockTheta.BaileyChain.Fifth.A3_A4 hq0 hq1).2

end MockTheta.FifthOrder.Fifth
