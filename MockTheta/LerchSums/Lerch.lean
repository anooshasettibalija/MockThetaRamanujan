import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.Mordell
import MockTheta.LerchSums.Theta

/-!
# The Lerch sum `μ`

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.4 The Lerch sum `μ`.

The Appell–Lerch series and its convergence, the Lerch sum
`μ(u, v; τ) = (e^{πiu} / ϑ(v; τ)) ∑_n (-1)ⁿ e^{πi(n²+n)τ + 2πinv} / (1 - e^{2πinτ + 2πiu})`, and
Zwegers' Propositions 1.4 (elliptic transformation laws, meromorphy, the shift identity, symmetry)
and 1.5 (the modular laws, with the Mordell integral `h` in the `S`-law).

## Main declarations
* `MockTheta.LerchSums.lattice` — `Λ = ℤτ + ℤ`.
* `MockTheta.LerchSums.lerchSeries_summable` — Lemma `p1:lem:lerch-conv`(a).
* `MockTheta.LerchSums.lerchMu` — Definition `p1:def:mu`.
* `MockTheta.LerchSums.theta_eq_altSum` — Lemma `p1:lem:theta-as-sum`.
* `MockTheta.LerchSums.lerchMu_add_one_left` … `MockTheta.LerchSums.lerchMu_symm` — Proposition
  `p1:prop:mu`, parts (1)–(8), one theorem per part (listed in its docstring).
* `MockTheta.LerchSums.lerchMu_add_add_sub` — Proposition `p1:prop:mu`(7).
* `MockTheta.LerchSums.lerchMu_tau_add_one`, `MockTheta.LerchSums.lerchMu_S` — Proposition
  `p1:prop:mu-mod` (Zwegers 1.5).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.4.1`, `2.4.2`, `2.4.3`,
`2.4.4`, `2.4.5`.
-/

namespace MockTheta.LerchSums

open Complex Real Filter Topology Set

/-- The lattice `Λ = ℤτ + ℤ`. -/
def lattice (τ : ℂ) : Set ℂ := {u | ∃ n m : ℤ, u = n * τ + m}

/-! ## Row 2.4.1 (`p1:lem:lerch-conv`) -/

/-- `L_n(u, v; τ) = (-1)ⁿ e^{πi(n² + n)τ + 2πinv} / (1 - e^{2πinτ + 2πiu})` (Lemma 2.4.1). -/
noncomputable def lerchTerm (n : ℤ) (u v τ : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
    (1 - cexp (2 * π * I * n * τ + 2 * π * I * u))

/-- `L(u, v; τ) = Σ_{n ∈ ℤ} L_n(u, v; τ)` (Lemma 2.4.1(a)). -/
noncomputable def lerchSeries (u v τ : ℂ) : ℂ := ∑' n : ℤ, lerchTerm n u v τ

/-- `L^{(n₀)} = Σ_{n ≠ n₀} L_n` (Lemma 2.4.1(b)). -/
noncomputable def lerchSeriesExcept (n₀ : ℤ) (u v τ : ℂ) : ℂ :=
  ∑' n : {n : ℤ // n ≠ n₀}, lerchTerm n u v τ

/-- `W = {(u, v, τ) | τ ∈ ℍ, u ∉ ℤτ + ℤ}` (Lemma 2.4.1(a)). -/
def lerchDomain : Set (ℂ × ℂ × ℂ) := {p | 0 < p.2.2.im ∧ p.1 ∉ lattice p.2.2}

/-- `W_{n₀} = {(u, v, τ) | τ ∈ ℍ, u + nτ ∉ ℤ for all n ≠ n₀}` (Lemma 2.4.1(b)). -/
def lerchDomainExcept (n₀ : ℤ) : Set (ℂ × ℂ × ℂ) :=
  {p | 0 < p.2.2.im ∧ ∀ n : ℤ, n ≠ n₀ → ∀ m : ℤ, p.1 + n * p.2.2 ≠ m}

private lemma norm_lerchNum (n : ℤ) (v τ : ℂ) :
    ‖(-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)‖ =
      Real.exp (-π * ((n : ℝ) ^ 2 + n) * τ.im - 2 * π * n * v.im) := by
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im, sq]; ring

private lemma norm_lerchX (n : ℤ) (u τ : ℂ) :
    ‖cexp (2 * π * I * n * τ + 2 * π * I * u)‖ = Real.exp (-2 * π * n * τ.im - 2 * π * u.im) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]; ring

/-- Tail bound of Lemma 2.4.1: for `Im τ ≥ ε`, `|Im u|, |Im v| ≤ B` and `2π|n|ε ≥ 2πB + 1`,
`|L_n| ≤ 2 e^{2πB} e^{-π(εn² - 2B|n|)}`. -/
private lemma norm_lerchTerm_tail {ε B : ℝ} (hB : 0 ≤ B) {u v τ : ℂ}
    (hτ : ε ≤ τ.im) (hu : |u.im| ≤ B) (hv : |v.im| ≤ B) {n : ℤ}
    (hn : 2 * π * B + 1 ≤ 2 * π * ε * |(n : ℝ)|) :
    ‖lerchTerm n u v τ‖ ≤
      2 * Real.exp (2 * π * B) * Real.exp (-π * (ε * n ^ 2 - 2 * B * |(n : ℝ)|)) := by
  unfold lerchTerm
  rw [norm_div, norm_lerchNum]
  have hπ := Real.pi_pos
  have hu' := abs_le.1 hu; have hv' := abs_le.1 hv
  set X := cexp (2 * π * I * n * τ + 2 * π * I * u)
  have hX := norm_lerchX n u τ
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9; rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  rcases le_or_gt 0 n with h0 | h0
  · -- `n ≥ 0`: `|X| ≤ 1/2`
    have habs : |(n : ℝ)| = n := abs_of_nonneg (by exact_mod_cast h0)
    rw [habs] at hn
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast h0
    have hXs : ‖X‖ ≤ 1 / 2 := by
      rw [hX]
      refine le_trans (Real.exp_le_exp.2 ?_) he1
      nlinarith [mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ 2 * π * n)]
    have hden : 1 / 2 ≤ ‖1 - X‖ := by
      have := norm_sub_norm_le (1 : ℂ) X; rw [norm_one] at this; linarith
    rw [div_le_iff₀ (by linarith), habs]
    calc Real.exp (-π * ((n : ℝ) ^ 2 + n) * τ.im - 2 * π * n * v.im)
        ≤ Real.exp (-π * (ε * n ^ 2 - 2 * B * n)) := by
          apply Real.exp_le_exp.2
          nlinarith [mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ π * (n ^ 2 + n)),
            mul_le_mul_of_nonneg_left hv'.1 (by positivity : (0 : ℝ) ≤ 2 * π * n)]
      _ ≤ 2 * Real.exp (2 * π * B) * Real.exp (-π * (ε * n ^ 2 - 2 * B * n)) * (1 / 2) := by
          have : 1 ≤ Real.exp (2 * π * B) := Real.one_le_exp (by positivity)
          nlinarith [Real.exp_pos (-π * (ε * n ^ 2 - 2 * B * n))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  · -- `n < 0`: `|X| ≥ 2`
    set m : ℝ := -(n : ℝ)
    have hm0 : 0 < m := by simp only [m]; exact_mod_cast neg_pos.2 h0
    have habs : |(n : ℝ)| = m := by simp only [m]; exact abs_of_neg (by exact_mod_cast h0)
    rw [habs] at hn
    have hXl : 2 ≤ ‖X‖ := by
      rw [hX]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      refine this.trans (Real.exp_le_exp.2 ?_)
      have hnm : (n : ℝ) = -m := by simp [m]
      rw [hnm]
      nlinarith [mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ 2 * π * m)]
    have hden : ‖X‖ / 2 ≤ ‖1 - X‖ := by
      have := norm_sub_norm_le X (1 : ℂ); rw [norm_one, norm_sub_rev] at this; linarith
    have hXpos : 0 < ‖X‖ := by linarith
    rw [div_le_iff₀ (by linarith), habs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (by positivity))
    rw [hX] at hXpos ⊢
    have hnm : (n : ℝ) = -m := by simp [m]
    rw [hnm]
    have key : -π * ((-m) ^ 2 + -m) * τ.im - 2 * π * -m * v.im ≤
        2 * π * B + -π * (ε * (-m) ^ 2 - 2 * B * m) + (-2 * π * -m * τ.im - 2 * π * u.im) := by
      nlinarith [mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ π * (m ^ 2 + m)),
        mul_le_mul_of_nonneg_left hv'.2 (by positivity : (0 : ℝ) ≤ 2 * π * m)]
    calc Real.exp (-π * ((-m) ^ 2 + -m) * τ.im - 2 * π * -m * v.im)
        ≤ Real.exp (2 * π * B + -π * (ε * (-m) ^ 2 - 2 * B * m) +
            (-2 * π * -m * τ.im - 2 * π * u.im)) := Real.exp_le_exp.2 key
      _ = 2 * Real.exp (2 * π * B) * Real.exp (-π * (ε * (-m) ^ 2 - 2 * B * m)) *
          (Real.exp (-2 * π * -m * τ.im - 2 * π * u.im) / 2) := by
          rw [Real.exp_add, Real.exp_add]; ring

private lemma lerch_den_ne_zero {n : ℤ} {u τ : ℂ} (h : ∀ m : ℤ, u + n * τ ≠ m) :
    1 - cexp (2 * π * I * n * τ + 2 * π * I * u) ≠ 0 := by
  intro h0
  rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff] at h0
  obtain ⟨m, hm⟩ := h0
  apply h m
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact mul_left_cancel₀ h2 (by linear_combination hm)

private lemma continuous_lerchNum (n : ℤ) :
    Continuous (fun p : ℂ × ℂ × ℂ ↦
      (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 + n) * p.2.2 + 2 * π * I * n * p.2.1)) := by
  fun_prop

private lemma continuous_lerchDen (n : ℤ) :
    Continuous (fun p : ℂ × ℂ × ℂ ↦ 1 - cexp (2 * π * I * n * p.2.2 + 2 * π * I * p.1)) := by
  fun_prop

/-- Lemma 2.4.1, local bound: near `p₀` (with `Im τ₀ > 0` and `u₀ + nτ₀ ∉ ℤ` for `n ∈ S`)
the terms `L_n`, `n ∈ S`, are bounded by a summable sequence. -/
private lemma lerchTerm_local_bound (S : Set ℤ) {p₀ : ℂ × ℂ × ℂ} (hτ : 0 < p₀.2.2.im)
    (hS : ∀ n ∈ S, ∀ m : ℤ, p₀.1 + n * p₀.2.2 ≠ m) :
    ∃ N ∈ 𝓝 p₀, ∃ M : ℤ → ℝ, Summable M ∧
      (∀ n ∈ S, ∀ p ∈ N, ‖lerchTerm n p.1 p.2.1 p.2.2‖ ≤ M n) ∧
      ∀ p ∈ N, 0 < p.2.2.im ∧ ∀ n ∈ S, ∀ m : ℤ, p.1 + n * p.2.2 ≠ m := by
  classical
  set ε := p₀.2.2.im / 2 with hεdef
  have hε : 0 < ε := by positivity
  set B := max |p₀.1.im| |p₀.2.1.im| + 1 with hBdef
  have hB : 0 ≤ B := by positivity
  have hπ := Real.pi_pos
  set N₁ : ℕ := ⌈(2 * π * B + 1) / (2 * π * ε)⌉₊
  -- the neighbourhood for the tails
  set N₀ : Set (ℂ × ℂ × ℂ) := {p | ε < p.2.2.im ∧ |p.1.im| < B ∧ |p.2.1.im| < B}
  have hN₀ : N₀ ∈ 𝓝 p₀ := by
    refine IsOpen.mem_nhds ?_ ⟨by linarith, by
      have := le_max_left |p₀.1.im| |p₀.2.1.im|; linarith, by
      have := le_max_right |p₀.1.im| |p₀.2.1.im|; linarith⟩
    exact (isOpen_lt continuous_const (Complex.continuous_im.comp
      (continuous_snd.comp continuous_snd))).inter
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst))
        continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp
        (continuous_fst.comp continuous_snd))) continuous_const))
  -- the finitely many middle terms
  set F : Finset ℤ := (Finset.Ioo (-(N₁ : ℤ)) N₁).filter (· ∈ S)
  set num : ℤ → ℂ × ℂ × ℂ → ℂ := fun n p ↦
    (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 + n) * p.2.2 + 2 * π * I * n * p.2.1)
  set den : ℤ → ℂ × ℂ × ℂ → ℂ := fun n p ↦ 1 - cexp (2 * π * I * n * p.2.2 + 2 * π * I * p.1)
  have hmid : ∀ᶠ p in 𝓝 p₀, ∀ n ∈ F, ‖den n p₀‖ / 2 < ‖den n p‖ ∧ ‖num n p‖ < ‖num n p₀‖ + 1 := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hnS : n ∈ S := (Finset.mem_filter.1 hn).2
    have hd0 : 0 < ‖den n p₀‖ := norm_pos_iff.2 (lerch_den_ne_zero (hS n hnS))
    have h1 : ∀ᶠ p in 𝓝 p₀, ‖den n p₀‖ / 2 < ‖den n p‖ :=
      continuousAt_const.eventually_lt (continuous_lerchDen n).norm.continuousAt
        (by linarith : ‖den n p₀‖ / 2 < ‖den n p₀‖)
    have h2 : ∀ᶠ p in 𝓝 p₀, ‖num n p‖ < ‖num n p₀‖ + 1 :=
      (continuous_lerchNum n).norm.continuousAt.eventually_lt continuousAt_const
        (by linarith : ‖num n p₀‖ < ‖num n p₀‖ + 1)
    exact h1.and h2
  set M : ℤ → ℝ := fun n ↦
    2 * Real.exp (2 * π * B) * Real.exp (-π * (ε * n ^ 2 - 2 * B * |(n : ℝ)|))
    + if n ∈ F then (‖num n p₀‖ + 1) / (‖den n p₀‖ / 2) else 0
  have hsmall : ∀ n : ℤ, ¬ (2 * π * B + 1 ≤ 2 * π * ε * |(n : ℝ)|) → n ∈ S → n ∈ F := by
    intro n hbig hn
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ?_, hn⟩
    have h1 : |(n : ℝ)| < (2 * π * B + 1) / (2 * π * ε) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h2 : |(n : ℝ)| < N₁ := h1.trans_le (Nat.le_ceil _)
    have h3 : |n| < (N₁ : ℤ) := by exact_mod_cast h2
    exact abs_lt.1 h3
  refine ⟨N₀ ∩ {p | ∀ n ∈ F, ‖den n p₀‖ / 2 < ‖den n p‖ ∧ ‖num n p‖ < ‖num n p₀‖ + 1},
    Filter.inter_mem hN₀ hmid, M, ?_, ?_, ?_⟩
  · refine Summable.add ?_ (summable_of_ne_finset_zero (s := F) fun n hn ↦ by simp [hn])
    have := (summable_pow_mul_jacobiTheta₂_term_bound B hε 0).mul_left (2 * Real.exp (2 * π * B))
    simpa using this
  · intro n hn p ⟨hp₀, hpF⟩
    have hM0 : 0 ≤ if n ∈ F then (‖num n p₀‖ + 1) / (‖den n p₀‖ / 2) else 0 := by
      split_ifs <;> positivity
    by_cases hbig : 2 * π * B + 1 ≤ 2 * π * ε * |(n : ℝ)|
    · exact (norm_lerchTerm_tail hB hp₀.1.le hp₀.2.1.le hp₀.2.2.le hbig).trans
        (le_add_of_nonneg_right hM0)
    · -- `|n| < N₁`, so `n ∈ F`
      have hnF : n ∈ F := hsmall n hbig hn
      obtain ⟨hd, hnum⟩ := hpF n hnF
      have hd0 : 0 < ‖den n p₀‖ / 2 :=
        by have := norm_pos_iff.2 (lerch_den_ne_zero (hS n hn)); positivity
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      simp only [hnF, ite_true]
      unfold lerchTerm
      rw [norm_div]
      exact div_le_div₀ (by positivity) hnum.le hd0 hd.le
  · intro p ⟨hp₀, hpF⟩
    refine ⟨lt_trans hε hp₀.1, fun n hn m hm ↦ ?_⟩
    by_cases hbig : 2 * π * B + 1 ≤ 2 * π * ε * |(n : ℝ)|
    · -- imaginary parts: `|n| Im τ = |Im u| < B`, impossible for large `|n|`
      have him := congrArg Complex.im hm
      simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
      have h1 : |(n : ℝ)| * p.2.2.im = |p.1.im| := by
        rw [show p.1.im = -(n * p.2.2.im) by linarith, abs_neg, abs_mul,
          abs_of_pos (lt_trans hε hp₀.1)]
      have h2 : |(n : ℝ)| * ε ≤ |(n : ℝ)| * p.2.2.im :=
        mul_le_mul_of_nonneg_left hp₀.1.le (abs_nonneg _)
      nlinarith [hp₀.2.1]
    · obtain ⟨hd, -⟩ := hpF n (hsmall n hbig hn)
      have hd0 : 0 < ‖den n p₀‖ := norm_pos_iff.2 (lerch_den_ne_zero (hS n hn))
      have : den n p = 0 := by
        simp only [den]
        rw [sub_eq_zero, eq_comm, show 2 * π * I * n * p.2.2 + 2 * π * I * p.1 =
          (m : ℂ) * (2 * π * I) by rw [← hm]; ring, Complex.exp_int_mul_two_pi_mul_I]
      rw [this, norm_zero] at hd
      linarith

/-- The domain `W_S = {τ ∈ ℍ, u + nτ ∉ ℤ for n ∈ S}` is open. -/
private lemma isOpen_lerchDomainS (S : Set ℤ) :
    IsOpen {p : ℂ × ℂ × ℂ | 0 < p.2.2.im ∧ ∀ n ∈ S, ∀ m : ℤ, p.1 + n * p.2.2 ≠ m} := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  obtain ⟨N, hN, -, -, -, hNW⟩ := lerchTerm_local_bound S hp₀.1 hp₀.2
  exact Filter.mem_of_superset hN hNW

private lemma lerchDomain_eq :
    lerchDomain = {p : ℂ × ℂ × ℂ | 0 < p.2.2.im ∧ ∀ n ∈ (univ : Set ℤ), ∀ m : ℤ,
      p.1 + n * p.2.2 ≠ m} := by
  ext p
  simp only [lerchDomain, lattice, mem_ofPred_eq, mem_univ, true_implies, not_exists]
  refine and_congr_right fun _ ↦ ⟨fun h n m hm ↦ h (-n) m (by push_cast; linear_combination hm),
    fun h n m hm ↦ h (-n) m (by rw [hm]; push_cast; ring)⟩

/-- Locally uniform convergence of `Σ_{n ∈ S} L_n` on `W_S`, for any index set. -/
private lemma tendstoLocallyUniformlyOn_lerchS (S : Set ℤ) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset S) (p : ℂ × ℂ × ℂ) ↦ ∑ n ∈ s, lerchTerm n p.1 p.2.1 p.2.2)
      (fun p ↦ ∑' n : S, lerchTerm n p.1 p.2.1 p.2.2) atTop
      {p : ℂ × ℂ × ℂ | 0 < p.2.2.im ∧ ∀ n ∈ S, ∀ m : ℤ, p.1 + n * p.2.2 ≠ m} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun p₀ hp₀ ↦ ?_
  obtain ⟨N, hN, M, hM, hb, -⟩ := lerchTerm_local_bound S hp₀.1 hp₀.2
  refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, ?_⟩
  exact tendstoUniformlyOn_tsum (hM.subtype (· ∈ S)) fun n p hp ↦ hb n n.2 p hp

private lemma summable_lerchS (S : Set ℤ) {p : ℂ × ℂ × ℂ} (hτ : 0 < p.2.2.im)
    (hS : ∀ n ∈ S, ∀ m : ℤ, p.1 + n * p.2.2 ≠ m) :
    Summable (fun n : S ↦ ‖lerchTerm n p.1 p.2.1 p.2.2‖) := by
  obtain ⟨N, hN, M, hM, hb, -⟩ := lerchTerm_local_bound S hτ hS
  exact (hM.subtype (· ∈ S)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ hb n n.2 p (mem_of_mem_nhds hN)

private lemma continuousAt_lerchTerm (n : ℤ) {p : ℂ × ℂ × ℂ} (h : ∀ m : ℤ, p.1 + n * p.2.2 ≠ m) :
    ContinuousAt (fun p : ℂ × ℂ × ℂ ↦ lerchTerm n p.1 p.2.1 p.2.2) p :=
  (continuous_lerchNum n).continuousAt.div (continuous_lerchDen n).continuousAt
    (lerch_den_ne_zero h)

/-- Each `L_n` is holomorphic along `z ↦ (a + bz, c + dz)` where its denominator does not vanish. -/
private lemma differentiableAt_lerchTerm_line (n : ℤ) (a b c d τ z : ℂ)
    (h : ∀ m : ℤ, a + b * z + n * τ ≠ m) :
    DifferentiableAt ℂ (fun z ↦ lerchTerm n (a + b * z) (c + d * z) τ) z := by
  have hden := lerch_den_ne_zero h
  unfold lerchTerm
  fun_prop (disch := exact hden)

private lemma lerch_mem_univ_of_not_mem_lattice {u τ : ℂ} (hu : u ∉ lattice τ) :
    ∀ n ∈ (univ : Set ℤ), ∀ m : ℤ, u + n * τ ≠ m := fun n _ m hm ↦
  hu ⟨-n, m, by push_cast; linear_combination hm⟩

/-- Locally uniform convergence of `Σ_{n ∈ ℤ} L_n` on `W` (statement (a), ℤ-indexed). -/
private lemma tendstoLocallyUniformlyOn_lerch :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℤ) (p : ℂ × ℂ × ℂ) ↦ ∑ n ∈ s, lerchTerm n p.1 p.2.1 p.2.2)
      (fun p ↦ lerchSeries p.1 p.2.1 p.2.2) atTop lerchDomain := by
  rw [lerchDomain_eq]
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun p₀ hp₀ ↦ ?_
  obtain ⟨N, hN, M, hM, hb, -⟩ := lerchTerm_local_bound univ hp₀.1 hp₀.2
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN,
    tendstoUniformlyOn_tsum hM fun n p hp ↦ hb n (mem_univ n) p hp⟩

private lemma isOpen_lerchDomain : IsOpen lerchDomain := by
  rw [lerchDomain_eq]; exact isOpen_lerchDomainS univ

private lemma isOpen_lattice_compl {τ : ℂ} (hτ : 0 < τ.im) : IsOpen (lattice τ)ᶜ := by
  have := isOpen_lerchDomain.preimage (by fun_prop : Continuous fun u : ℂ ↦ (u, (0 : ℂ), τ))
  convert this using 1
  ext u; simp [lerchDomain, hτ]

private lemma tendstoLocallyUniformlyOn_lerchExcept (n₀ : ℤ) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset {n : ℤ // n ≠ n₀}) (p : ℂ × ℂ × ℂ) ↦
        ∑ n ∈ s, lerchTerm n p.1 p.2.1 p.2.2)
      (fun p ↦ lerchSeriesExcept n₀ p.1 p.2.1 p.2.2) atTop (lerchDomainExcept n₀) :=
  tendstoLocallyUniformlyOn_lerchS {n | n ≠ n₀}

private lemma isOpen_lerchDomainExcept (n₀ : ℤ) : IsOpen (lerchDomainExcept n₀) :=
  isOpen_lerchDomainS {n | n ≠ n₀}

/-- **Lemma 2.4.1(a)** (`p1:lem:lerch-conv`). For `τ ∈ ℍ`, `v ∈ ℂ`, `u ∉ ℤτ + ℤ`, the series
`L(u, v; τ)` converges absolutely. -/
theorem lerchSeries_summable {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) :
    Summable (fun n : ℤ ↦ ‖lerchTerm n u v τ‖) := by
  obtain ⟨N, hN, M, hM, hb, -⟩ := lerchTerm_local_bound (p₀ := (u, v, τ)) univ hτ
    (lerch_mem_univ_of_not_mem_lattice hu)
  refine hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  exact hb n (mem_univ n) (u, v, τ) (mem_of_mem_nhds hN)

/-- Lemma 2.4.1(a): the convergence is locally uniform in `(u, v, τ)` on `W`. -/
theorem lerchSeries_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℤ) (p : ℂ × ℂ × ℂ) ↦ ∑ n ∈ s, lerchTerm n p.1 p.2.1 p.2.2)
      (fun p ↦ lerchSeries p.1 p.2.1 p.2.2) atTop lerchDomain := by
  exact tendstoLocallyUniformlyOn_lerch

/-- Lemma 2.4.1(a): for fixed `τ ∈ ℍ`, `L` is jointly continuous on `(ℂ \ Λ) × ℂ`. -/
theorem lerchSeries_continuousOn {τ : ℂ} (hτ : 0 < τ.im) :
    ContinuousOn (fun p : ℂ × ℂ ↦ lerchSeries p.1 p.2 τ) ((lattice τ)ᶜ ×ˢ univ) := by
  have h := tendstoLocallyUniformlyOn_lerch.comp (t := (lattice τ)ᶜ ×ˢ univ)
    (fun p : ℂ × ℂ ↦ (p.1, p.2, τ)) (fun p hp ↦ ⟨hτ, hp.1⟩)
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, p.2, τ)).continuousOn
  refine h.continuousOn (Eventually.of_forall fun s ↦ ?_).frequently
  refine continuousOn_finsetSum _ fun n _ p hp ↦ ?_
  exact ((continuousAt_lerchTerm n (lerch_mem_univ_of_not_mem_lattice hp.1 n (mem_univ n))).comp
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, p.2, τ)).continuousAt).continuousWithinAt

/-- Lemma 2.4.1(a): for fixed `τ ∈ ℍ` and `v`, `L` is holomorphic in `u` on `ℂ \ Λ`. -/
theorem lerchSeries_differentiableOn_u {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    DifferentiableOn ℂ (fun u ↦ lerchSeries u v τ) (lattice τ)ᶜ := by
  have h := tendstoLocallyUniformlyOn_lerch.comp (t := (lattice τ)ᶜ) (fun u : ℂ ↦ (u, v, τ))
    (fun u hu ↦ ⟨hτ, hu⟩) (by fun_prop : Continuous fun u : ℂ ↦ (u, v, τ)).continuousOn
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_) (isOpen_lattice_compl hτ)
  refine DifferentiableOn.fun_sum fun n _ u hu ↦ ?_
  have := differentiableAt_lerchTerm_line n 0 1 v 0 τ u (by
    simpa using lerch_mem_univ_of_not_mem_lattice hu n (mem_univ n))
  simp only [zero_add, one_mul, zero_mul, add_zero] at this
  exact this.differentiableWithinAt

/-- Lemma 2.4.1(a): for fixed `τ ∈ ℍ` and `u ∉ Λ`, `L` is holomorphic in `v`. -/
theorem lerchSeries_differentiable_v {τ u : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) :
    Differentiable ℂ (fun v ↦ lerchSeries u v τ) := by
  have h := tendstoLocallyUniformlyOn_lerch.comp (t := univ) (fun v : ℂ ↦ (u, v, τ))
    (fun v _ ↦ ⟨hτ, hu⟩) (by fun_prop : Continuous fun v : ℂ ↦ (u, v, τ)).continuousOn
  rw [← differentiableOn_univ]
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_) isOpen_univ
  refine DifferentiableOn.fun_sum fun n _ v _ ↦ ?_
  have := differentiableAt_lerchTerm_line n u 0 0 1 τ v (by
    simpa using lerch_mem_univ_of_not_mem_lattice hu n (mem_univ n))
  simp only [zero_mul, add_zero, zero_add, one_mul] at this
  exact this.differentiableWithinAt

/-- Lemma 2.4.1(a): `L` is holomorphic along every line `z ↦ (u + z, v + z)`. -/
theorem lerchSeries_differentiableOn_diag {τ : ℂ} (hτ : 0 < τ.im) (u v : ℂ) :
    DifferentiableOn ℂ (fun z ↦ lerchSeries (u + z) (v + z) τ) {z | u + z ∉ lattice τ} := by
  have h := tendstoLocallyUniformlyOn_lerch.comp (t := {z | u + z ∉ lattice τ})
    (fun z : ℂ ↦ (u + z, v + z, τ)) (fun z hz ↦ ⟨hτ, hz⟩)
    (by fun_prop : Continuous fun z : ℂ ↦ (u + z, v + z, τ)).continuousOn
  have hU : IsOpen {z | u + z ∉ lattice τ} :=
    (isOpen_lattice_compl hτ).preimage (by fun_prop)
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_) hU
  refine DifferentiableOn.fun_sum fun n _ z hz ↦ ?_
  have := differentiableAt_lerchTerm_line n u 1 v 1 τ z (by
    simpa using lerch_mem_univ_of_not_mem_lattice hz n (mem_univ n))
  simp only [one_mul] at this
  exact this.differentiableWithinAt

/-- **Lemma 2.4.1(b)**. `L^{(n₀)}` converges absolutely on `W_{n₀}`. -/
theorem lerchSeriesExcept_summable (n₀ : ℤ) {u v τ : ℂ}
    (hp : (u, v, τ) ∈ lerchDomainExcept n₀) :
    Summable (fun n : {n : ℤ // n ≠ n₀} ↦ ‖lerchTerm n u v τ‖) := by
  exact summable_lerchS {n | n ≠ n₀} (p := (u, v, τ)) hp.1 hp.2

/-- Lemma 2.4.1(b): the convergence is locally uniform in `(u, v, τ)` on `W_{n₀}`. -/
theorem lerchSeriesExcept_tendstoLocallyUniformlyOn (n₀ : ℤ) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset {n : ℤ // n ≠ n₀}) (p : ℂ × ℂ × ℂ) ↦
        ∑ n ∈ s, lerchTerm n p.1 p.2.1 p.2.2)
      (fun p ↦ lerchSeriesExcept n₀ p.1 p.2.1 p.2.2) atTop (lerchDomainExcept n₀) := by
  exact tendstoLocallyUniformlyOn_lerchS {n | n ≠ n₀}

/-- Lemma 2.4.1(b): `W_{n₀}` contains `W` and, for every `τ ∈ ℍ`, the points
`u ∈ -n₀τ + ℤ`. -/
theorem lerchDomain_subset_except (n₀ : ℤ) :
    lerchDomain ⊆ lerchDomainExcept n₀ ∧
      ∀ τ : ℂ, 0 < τ.im → ∀ (m : ℤ) (v : ℂ), (-n₀ * τ + m, v, τ) ∈ lerchDomainExcept n₀ := by
  refine ⟨fun p hp ↦ ⟨hp.1, fun n _ m ↦ lerch_mem_univ_of_not_mem_lattice hp.2 n (mem_univ n) m⟩,
    fun τ hτ m v ↦ ⟨hτ, fun n hn m' hm' ↦ ?_⟩⟩
  have him := congrArg Complex.im hm'
  simp only [add_im, mul_im, neg_re, intCast_re, neg_im, intCast_im, zero_mul, add_zero,
    neg_zero] at him
  have : ((n : ℝ) - n₀) * τ.im = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hn (by exact_mod_cast sub_eq_zero.1 h)
  · linarith

/-- Lemma 2.4.1(b): for fixed `τ`, `L^{(n₀)}` is jointly continuous on `W_{n₀}(τ) × ℂ`. -/
theorem lerchSeriesExcept_continuousOn (n₀ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    ContinuousOn (fun p : ℂ × ℂ ↦ lerchSeriesExcept n₀ p.1 p.2 τ)
      {p | (p.1, p.2, τ) ∈ lerchDomainExcept n₀} := by
  have h := (tendstoLocallyUniformlyOn_lerchExcept n₀).comp
    (t := {p : ℂ × ℂ | (p.1, p.2, τ) ∈ lerchDomainExcept n₀})
    (fun p : ℂ × ℂ ↦ (p.1, p.2, τ)) (fun p (hp : (p.1, p.2, τ) ∈ lerchDomainExcept n₀) ↦ hp)
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, p.2, τ)).continuousOn
  refine h.continuousOn (Eventually.of_forall fun s ↦ ?_).frequently
  refine continuousOn_finsetSum _ fun n _ p hp ↦ ?_
  have hp' : (p.1, p.2, τ) ∈ lerchDomainExcept n₀ := hp
  exact (ContinuousAt.comp (f := fun p : ℂ × ℂ ↦ (p.1, p.2, τ)) (x := p)
    (continuousAt_lerchTerm n (hp'.2 n n.2))
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, p.2, τ)).continuousAt).continuousWithinAt

/-- Lemma 2.4.1(b): for fixed `τ` and `v`, `L^{(n₀)}` is holomorphic in `u` on `W_{n₀}(τ)`. -/
theorem lerchSeriesExcept_differentiableOn_u (n₀ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    DifferentiableOn ℂ (fun u ↦ lerchSeriesExcept n₀ u v τ)
      {u | (u, v, τ) ∈ lerchDomainExcept n₀} := by
  have h := (tendstoLocallyUniformlyOn_lerchExcept n₀).comp
    (t := {u | (u, v, τ) ∈ lerchDomainExcept n₀}) (fun u : ℂ ↦ (u, v, τ)) (fun u hu ↦ hu)
    (by fun_prop : Continuous fun u : ℂ ↦ (u, v, τ)).continuousOn
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_)
    ((isOpen_lerchDomainExcept n₀).preimage (by fun_prop))
  refine DifferentiableOn.fun_sum fun n _ u hu ↦ ?_
  have := differentiableAt_lerchTerm_line n 0 1 v 0 τ u (by simpa using hu.2 n n.2)
  simp only [zero_add, one_mul, zero_mul, add_zero] at this
  exact this.differentiableWithinAt

/-- Lemma 2.4.1(b): for fixed `τ` and `u ∈ W_{n₀}(τ)`, `L^{(n₀)}` is holomorphic in `v`. -/
theorem lerchSeriesExcept_differentiable_v (n₀ : ℤ) {τ u : ℂ}
    (hu : ∀ v : ℂ, (u, v, τ) ∈ lerchDomainExcept n₀) :
    Differentiable ℂ (fun v ↦ lerchSeriesExcept n₀ u v τ) := by
  have h := (tendstoLocallyUniformlyOn_lerchExcept n₀).comp (t := univ) (fun v : ℂ ↦ (u, v, τ))
    (fun v _ ↦ hu v) (by fun_prop : Continuous fun v : ℂ ↦ (u, v, τ)).continuousOn
  rw [← differentiableOn_univ]
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_) isOpen_univ
  refine DifferentiableOn.fun_sum fun n _ v _ ↦ ?_
  have := differentiableAt_lerchTerm_line n u 0 0 1 τ v (by simpa using (hu v).2 n n.2)
  simp only [zero_mul, add_zero, zero_add, one_mul] at this
  exact this.differentiableWithinAt

/-- Lemma 2.4.1(b): `L^{(n₀)}` is holomorphic along every line `z ↦ (u + z, v + z)`. -/
theorem lerchSeriesExcept_differentiableOn_diag (n₀ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (u v : ℂ) :
    DifferentiableOn ℂ (fun z ↦ lerchSeriesExcept n₀ (u + z) (v + z) τ)
      {z | (u + z, v + z, τ) ∈ lerchDomainExcept n₀} := by
  have h := (tendstoLocallyUniformlyOn_lerchExcept n₀).comp
    (t := {z | (u + z, v + z, τ) ∈ lerchDomainExcept n₀})
    (fun z : ℂ ↦ (u + z, v + z, τ)) (fun z hz ↦ hz)
    (by fun_prop : Continuous fun z : ℂ ↦ (u + z, v + z, τ)).continuousOn
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_)
    ((isOpen_lerchDomainExcept n₀).preimage (by fun_prop))
  refine DifferentiableOn.fun_sum fun n _ z hz ↦ ?_
  have := differentiableAt_lerchTerm_line n u 1 v 1 τ z (by simpa using hz.2 n n.2)
  simp only [one_mul] at this
  exact this.differentiableWithinAt

/-- Lemma 2.4.1(b): `L = L_{n₀} + L^{(n₀)}` (wherever `L` is defined). -/
theorem lerchSeries_eq_term_add_except (n₀ : ℤ) {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) :
    lerchSeries u v τ = lerchTerm n₀ u v τ + lerchSeriesExcept n₀ u v τ := by
  obtain ⟨N, hN, M, hM, hb, -⟩ := lerchTerm_local_bound (p₀ := (u, v, τ)) univ hτ
    (lerch_mem_univ_of_not_mem_lattice hu)
  have hs : Summable (fun n : ℤ ↦ lerchTerm n u v τ) := by
    refine Summable.of_norm (hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    exact hb n (mem_univ n) (u, v, τ) (mem_of_mem_nhds hN)
  unfold lerchSeries lerchSeriesExcept
  rw [← hs.tsum_subtype_add_tsum_subtype_compl {n₀},
    tsum_singleton n₀ (fun n ↦ lerchTerm n u v τ)]
  rfl

/-- Lemma 2.4.1(b): at `u₀ ∈ -n₀τ + ℤ`, `L_{n₀}` has at most a simple pole in `u`. -/
theorem lerchTerm_simple_pole (n₀ m : ℤ) (v τ : ℂ) (hτ : 0 < τ.im) :
    ∃ c : ℂ, Tendsto (fun u ↦ (u - (-n₀ * τ + m)) * lerchTerm n₀ u v τ)
      (𝓝[≠] (-n₀ * τ + m)) (𝓝 c) := by
  set N := (-1 : ℂ) ^ n₀ * cexp (π * I * ((n₀ : ℂ) ^ 2 + n₀) * τ + 2 * π * I * n₀ * v)
  have hg0 : 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * (-n₀ * τ + m)) = 0 := by
    rw [show 2 * π * I * n₀ * τ + 2 * π * I * (-n₀ * τ + m) = (m : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have hg' : HasDerivAt (fun u : ℂ ↦ 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * u))
      (-(2 * π * I)) (-n₀ * τ + m) := by
    have := (((hasDerivAt_id (-n₀ * τ + (m : ℂ))).const_mul (2 * π * I)).const_add
      (2 * π * I * n₀ * τ)).cexp.const_sub 1
    refine this.congr_deriv ?_
    rw [show 2 * π * I * n₀ * τ + 2 * π * I * id (-n₀ * τ + (m : ℂ)) = (m : ℂ) * (2 * π * I) by
      simp only [id]; ring, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have hslope := hasDerivAt_iff_tendsto_slope.1 hg'
  have h2 : (-(2 * π * I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨N / -(2 * π * I), (tendsto_const_nhds.div hslope h2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u - (-n₀ * τ + m) ≠ 0 := sub_ne_zero.2 hu
  simp only [Pi.div_apply]
  rw [slope_def_field, hg0, sub_zero]
  unfold lerchTerm
  rw [div_div_eq_mul_div]
  ring

/-! ## Row 2.4.2 (`p1:def:mu`) -/

/-- **Definition 2.4.2** (`p1:def:mu`). For `u, v ∉ ℤτ + ℤ` and `τ ∈ ℍ`,
`μ(u, v; τ) = (e^{πiu} / ϑ(v; τ)) Σ_{n ∈ ℤ} (-1)ⁿ e^{πi(n² + n)τ + 2πinv} / (1 - e^{2πinτ + 2πiu})`.
-/
noncomputable def lerchMu (u v τ : ℂ) : ℂ :=
  cexp (π * I * u) / jacobiTheta v τ * lerchSeries u v τ

/-! ## Row 2.4.3 (`p1:lem:theta-as-sum`) -/

private lemma altSum_term (n : ℤ) (v τ : ℂ) :
    I * cexp (-π * I * τ / 4 + π * I * v) * jacobiThetaTerm n v τ =
      (-1 : ℂ) ^ (n + 1) *
        cexp (π * I * (((n + 1 : ℤ) : ℂ) ^ 2 - ((n + 1 : ℤ) : ℂ)) * τ +
          2 * π * I * ((n + 1 : ℤ) : ℂ) * v) := by
  unfold jacobiThetaTerm
  have hI : I = cexp (π * I / 2) := by
    rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hm : (-1 : ℂ) ^ (n + 1) = cexp (((n + 1 : ℤ) : ℂ) * (π * I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [show I * cexp (-π * I * τ / 4 + π * I * v) =
      cexp (π * I / 2 + (-π * I * τ / 4 + π * I * v)) by
    rw [Complex.exp_add _ (-π * I * τ / 4 + π * I * v), ← hI],
    hm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Lemma 2.4.3** (`p1:lem:theta-as-sum`). For `v ∈ ℂ`, `τ ∈ ℍ`,
`i e^{-πiτ/4 + πiv} ϑ(v; τ) = Σ_{n ∈ ℤ} (-1)ⁿ e^{πi(n² - n)τ + 2πinv}`. -/
theorem theta_eq_altSum (v τ : ℂ) (hτ : 0 < τ.im) :
    I * cexp (-π * I * τ / 4 + π * I * v) * jacobiTheta v τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) := by
  unfold jacobiTheta
  rw [← tsum_mul_left]
  simp_rw [altSum_term]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v))

/-! ## Row 2.4.4 (`p1:prop:mu`)

Proposition 2.4.4 (Zwegers 1.4), for `u, v ∉ ℤτ + ℤ`, `τ ∈ ℍ`, one theorem per part:
(1) `lerchMu_add_one_left`, (2) `lerchMu_add_one_right`, (3) `lerchMu_add_tau_left`,
(4) `lerchMu_add_tau_add_tau`, (5) `lerchMu_neg_neg`, (6) `lerchMu_meromorphicOn`,
`lerchMu_differentiableOn_u`, `lerchMu_simple_pole`, `lerchMu_residue_zero`,
`lerchMu_continuousOn`, `lerchMu_differentiableOn_v`, `lerchMu_differentiableOn_diag`,
(7) `lerchMu_add_add_sub`, (8) `lerchMu_symm`. -/

private lemma jacobiTheta_ne_zero_of_not_mem {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) :
    jacobiTheta v τ ≠ 0 := fun h ↦ hv ((jacobiTheta_eq_zero_iff v τ hτ).1 h)

private lemma lerchSeries_add_one_left (u v τ : ℂ) :
    lerchSeries (u + 1) v τ = lerchSeries u v τ := by
  unfold lerchSeries lerchTerm
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * π * I * n * τ + 2 * π * I * (u + 1) = (2 * π * I * n * τ + 2 * π * I * u) +
    2 * π * I by ring, Complex.exp_add (2 * π * I * n * τ + 2 * π * I * u),
    Complex.exp_two_pi_mul_I, mul_one]

private lemma lerchSeries_add_one_right (u v τ : ℂ) :
    lerchSeries u (v + 1) τ = lerchSeries u v τ := by
  unfold lerchSeries lerchTerm
  refine tsum_congr fun n ↦ ?_
  rw [show π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + 1) =
    (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) + n * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma lerchSeries_add_tau_add_tau (u v τ : ℂ) :
    lerchSeries (u + τ) (v + τ) τ = -cexp (-2 * π * I * τ - 2 * π * I * v) * lerchSeries u v τ := by
  unfold lerchSeries
  rw [← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.subRight_apply]
  unfold lerchTerm
  push_cast
  have hz : (-1 : ℂ) ^ (k - 1) = -(-1 : ℂ) ^ k := by
    rw [zpow_sub₀ (by norm_num), zpow_one]; ring
  rw [hz, show 2 * π * I * ((k : ℂ) - 1) * τ + 2 * π * I * (u + τ) =
    2 * π * I * k * τ + 2 * π * I * u by ring]
  rw [show π * I * (((k : ℂ) - 1) ^ 2 + ((k : ℂ) - 1)) * τ + 2 * π * I * ((k : ℂ) - 1) * (v + τ) =
    (-2 * π * I * τ - 2 * π * I * v) + (π * I * ((k : ℂ) ^ 2 + k) * τ + 2 * π * I * k * v) by ring,
    Complex.exp_add]
  ring

private lemma lerchSeries_neg (u v τ : ℂ) :
    lerchSeries (-u) (-v) τ = -cexp (2 * π * I * u) * lerchSeries u v τ := by
  unfold lerchSeries
  rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq (fun n ↦ -cexp (2 * π * I * u) * lerchTerm n u v τ)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  unfold lerchTerm
  push_cast
  set X := cexp (2 * π * I * n * τ + 2 * π * I * (-u))
  have hX : cexp (2 * π * I * -(n : ℂ) * τ + 2 * π * I * u) = X⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hz : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [hX, hz]
  have hnum : cexp (π * I * ((-(n : ℂ)) ^ 2 + -(n : ℂ)) * τ + 2 * π * I * -(n : ℂ) * v) =
      cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (-v)) * X⁻¹ *
        cexp (-(2 * π * I * u)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hnum]
  have he : cexp (2 * π * I * u) * cexp (-(2 * π * I * u)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h1 : 1 - X⁻¹ = -X⁻¹ * (1 - X) := by field_simp; ring
  rw [h1]
  set N := (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (-v))
  rw [neg_mul X⁻¹, div_neg]
  rw [show -cexp (2 * π * I * u) * -((-1 : ℂ) ^ n * (cexp (π * I * ((n : ℂ) ^ 2 + n) * τ +
      2 * π * I * n * (-v)) * X⁻¹ * cexp (-(2 * π * I * u))) / (X⁻¹ * (1 - X))) =
      (cexp (2 * π * I * u) * cexp (-(2 * π * I * u))) * (X⁻¹ * N) / (X⁻¹ * (1 - X)) by
    simp only [N]; ring, he, one_mul, mul_div_mul_left _ _ (inv_ne_zero hX0)]

private lemma add_tau_not_mem {u τ : ℂ} (hu : u ∉ lattice τ) : u + τ ∉ lattice τ := by
  rintro ⟨n, m, h⟩; exact hu ⟨n - 1, m, by push_cast; linear_combination h⟩

private lemma lerch_X_ne_one {u τ : ℂ} (hu : u ∉ lattice τ) (n : ℤ) :
    1 - cexp (2 * π * I * n * τ + 2 * π * I * u) ≠ 0 := by
  intro h0
  rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff] at h0
  obtain ⟨m, hm⟩ := h0
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact hu ⟨-n, m, mul_left_cancel₀ h2 (by push_cast; linear_combination hm)⟩

/-- The telescoping step in the proof of Proposition 2.4.4(3). -/
private lemma altSum_eq_lerch {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) =
      -cexp (2 * π * I * v) * lerchSeries (u + τ) v τ -
        cexp (2 * π * I * u) * lerchSeries u v τ := by
  set a : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v)
  set A : ℤ → ℂ := fun n ↦ -cexp (2 * π * I * v) * lerchTerm (n - 1) (u + τ) v τ
  have hL : Summable (fun n : ℤ ↦ lerchTerm n u v τ) := (lerchSeries_summable hτ hu).of_norm
  have hL' : Summable (fun n : ℤ ↦ lerchTerm n (u + τ) v τ) :=
    (lerchSeries_summable hτ (add_tau_not_mem hu)).of_norm
  have hA : Summable A :=
    (hL'.comp_injective (sub_left_injective (b := (1 : ℤ)))).mul_left (-cexp (2 * π * I * v))
  have hpt : ∀ n, a n = A n - cexp (2 * π * I * u) * lerchTerm n u v τ := by
    intro n
    simp only [a, A]
    unfold lerchTerm
    have hd := lerch_X_ne_one hu n
    have hden : 1 - cexp (2 * π * I * ((n - 1 : ℤ) : ℂ) * τ + 2 * π * I * (u + τ)) =
        1 - cexp (2 * π * I * n * τ + 2 * π * I * u) := by
      congr 2; push_cast; ring
    rw [hden]
    have hz : (-1 : ℂ) ^ (n - 1) = -(-1 : ℂ) ^ n := by rw [zpow_sub₀ (by norm_num), zpow_one]; ring
    rw [hz]
    have e1 : cexp (2 * π * I * v) * cexp (π * I * (((n - 1 : ℤ) : ℂ) ^ 2 + ((n - 1 : ℤ) : ℂ)) * τ +
        2 * π * I * ((n - 1 : ℤ) : ℂ) * v) =
        cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp (2 * π * I * u) * cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) =
        cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) *
          cexp (2 * π * I * n * τ + 2 * π * I * u) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    set D := 1 - cexp (2 * π * I * n * τ + 2 * π * I * u)
    set aN := (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v)
    have hA' : -cexp (2 * π * I * v) * (-(-1 : ℂ) ^ n * cexp (π * I * (((n - 1 : ℤ) : ℂ) ^ 2 +
        ((n - 1 : ℤ) : ℂ)) * τ + 2 * π * I * ((n - 1 : ℤ) : ℂ) * v) / D) = aN / D := by
      rw [show -cexp (2 * π * I * v) * (-(-1 : ℂ) ^ n * cexp (π * I * (((n - 1 : ℤ) : ℂ) ^ 2 +
          ((n - 1 : ℤ) : ℂ)) * τ + 2 * π * I * ((n - 1 : ℤ) : ℂ) * v) / D) =
          (-1 : ℂ) ^ n * (cexp (2 * π * I * v) * cexp (π * I * (((n - 1 : ℤ) : ℂ) ^ 2 +
          ((n - 1 : ℤ) : ℂ)) * τ + 2 * π * I * ((n - 1 : ℤ) : ℂ) * v)) / D by ring, e1]
    have hL'' : cexp (2 * π * I * u) * ((-1 : ℂ) ^ n *
        cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) / D) =
        aN * cexp (2 * π * I * n * τ + 2 * π * I * u) / D := by
      rw [show cexp (2 * π * I * u) * ((-1 : ℂ) ^ n *
          cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) / D) =
          (-1 : ℂ) ^ n * (cexp (2 * π * I * u) *
          cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) / D by ring, e2]
      simp only [aN]; ring
    rw [hA', hL'', ← sub_div, show aN - aN * cexp (2 * π * I * n * τ + 2 * π * I * u) = aN * D by
      simp only [D]; ring, mul_div_assoc, div_self hd, mul_one]
  have hAs : ∑' n, A n = -cexp (2 * π * I * v) * lerchSeries (u + τ) v τ := by
    have h := (Equiv.subRight (1 : ℤ)).tsum_eq (fun n ↦ lerchTerm n (u + τ) v τ)
    simp only [Equiv.subRight_apply] at h
    simp only [A]
    rw [tsum_mul_left, h]
    rfl
  rw [tsum_congr hpt, hA.tsum_sub (hL.mul_left _), hAs, tsum_mul_left]
  rfl

/-- **Proposition 2.4.4(1)**. `μ(u + 1, v) = -μ(u, v)`. -/
theorem lerchMu_add_one_left {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : lerchMu (u + 1) v τ = -lerchMu u v τ := by
  unfold lerchMu
  rw [lerchSeries_add_one_left, show π * I * (u + 1) = π * I * u + π * I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

/-- **Proposition 2.4.4(2)**. `μ(u, v + 1) = -μ(u, v)`. -/
theorem lerchMu_add_one_right {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : lerchMu u (v + 1) τ = -lerchMu u v τ := by
  unfold lerchMu
  rw [lerchSeries_add_one_right, jacobiTheta_add_one v τ hτ, div_neg]
  ring

/-- **Proposition 2.4.4(3)**.
`μ(u, v) + e^{-2πi(u - v) - πiτ} μ(u + τ, v) = -i e^{-πi(u - v) - πiτ/4}`. -/
theorem lerchMu_add_tau_left {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) :
    lerchMu u v τ + cexp (-2 * π * I * (u - v) - π * I * τ) * lerchMu (u + τ) v τ =
      -I * cexp (-π * I * (u - v) - π * I * τ / 4) := by
  have hθ := jacobiTheta_ne_zero_of_not_mem hτ hv
  have hAlt := theta_eq_altSum v τ hτ
  have hS := altSum_eq_lerch (v := v) hτ hu
  set L := lerchSeries u v τ
  set L' := lerchSeries (u + τ) v τ
  have e1 : cexp (-2 * π * I * (u - v) - π * I * τ) * cexp (π * I * (u + τ)) =
      cexp (-(π * I * u)) * cexp (2 * π * I * v) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have e2 : cexp (π * I * u) = cexp (-(π * I * u)) * cexp (2 * π * I * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : -I * cexp (-π * I * (u - v) - π * I * τ / 4) =
      -I * cexp (-(π * I * u)) * cexp (-π * I * τ / 4 + π * I * v) := by
    rw [mul_assoc (-I) (cexp (-(π * I * u))), ← Complex.exp_add]; congr 2; ring
  unfold lerchMu
  rw [show cexp (π * I * u) / jacobiTheta v τ * L +
      cexp (-2 * π * I * (u - v) - π * I * τ) * (cexp (π * I * (u + τ)) / jacobiTheta v τ * L') =
      (cexp (π * I * u) * L + cexp (-2 * π * I * (u - v) - π * I * τ) *
        cexp (π * I * (u + τ)) * L') / jacobiTheta v τ by ring, div_eq_iff hθ]
  linear_combination L * e2 + L' * e1 + cexp (-(π * I * u)) * hS + cexp (-(π * I * u)) * hAlt -
    jacobiTheta v τ * e3

/-- **Proposition 2.4.4(4)**. `μ(u + τ, v + τ) = μ(u, v)`. -/
theorem lerchMu_add_tau_add_tau {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : lerchMu (u + τ) (v + τ) τ = lerchMu u v τ := by
  have hθ := jacobiTheta_ne_zero_of_not_mem hτ hv
  unfold lerchMu
  rw [lerchSeries_add_tau_add_tau, jacobiTheta_add_tau v τ hτ]
  have he : cexp (π * I * (u + τ)) * cexp (-2 * π * I * τ - 2 * π * I * v) =
      cexp (π * I * u) * cexp (-π * I * τ - 2 * π * I * v) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have he0 : cexp (-π * I * τ - 2 * π * I * v) ≠ 0 := Complex.exp_ne_zero _
  calc cexp (π * I * (u + τ)) / (-cexp (-π * I * τ - 2 * π * I * v) * jacobiTheta v τ) *
        (-cexp (-2 * π * I * τ - 2 * π * I * v) * lerchSeries u v τ)
      = (cexp (π * I * (u + τ)) * cexp (-2 * π * I * τ - 2 * π * I * v)) * lerchSeries u v τ /
          (cexp (-π * I * τ - 2 * π * I * v) * jacobiTheta v τ) := by ring
    _ = cexp (-π * I * τ - 2 * π * I * v) * (cexp (π * I * u) * lerchSeries u v τ) /
          (cexp (-π * I * τ - 2 * π * I * v) * jacobiTheta v τ) := by rw [he]; ring
    _ = _ := by rw [mul_div_mul_left _ _ he0]; ring

/-- **Proposition 2.4.4(5)**. `μ(-u, -v) = μ(u, v)`. -/
theorem lerchMu_neg_neg {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : lerchMu (-u) (-v) τ = lerchMu u v τ := by
  have hθ := jacobiTheta_ne_zero_of_not_mem hτ hv
  unfold lerchMu
  rw [lerchSeries_neg, jacobiTheta_neg v τ hτ]
  have he : cexp (π * I * -u) * cexp (2 * π * I * u) = cexp (π * I * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc cexp (π * I * -u) / -jacobiTheta v τ * (-cexp (2 * π * I * u) * lerchSeries u v τ)
      = (cexp (π * I * -u) * cexp (2 * π * I * u)) / jacobiTheta v τ * lerchSeries u v τ := by
        ring
    _ = _ := by rw [he]

private lemma mem_lerchExcept_nhds {τ : ℂ} (hτ : 0 < τ.im) (n₀ m : ℤ) (v : ℂ) :
    {u | (u, v, τ) ∈ lerchDomainExcept n₀} ∈ 𝓝 (-n₀ * τ + m) :=
  ((isOpen_lerchDomainExcept n₀).preimage (by fun_prop : Continuous fun u : ℂ ↦ (u, v, τ))).mem_nhds
    ((lerchDomain_subset_except n₀).2 τ hτ m v)

/-- Near a lattice point `u₀`, no other point of the lattice. -/
private lemma eventually_not_mem_lattice {τ : ℂ} (hτ : 0 < τ.im) (n₀ m : ℤ) :
    ∀ᶠ u in 𝓝[≠] (-n₀ * τ + m), u ∉ lattice τ := by
  have h1 := mem_lerchExcept_nhds hτ n₀ m 0
  have h2 : Metric.ball (-n₀ * τ + m) 1 ∈ 𝓝 (-n₀ * τ + (m : ℂ)) := Metric.ball_mem_nhds _ one_pos
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with u hu1 hu2 hu3
  rintro ⟨n, m', rfl⟩
  by_cases hn : -n = n₀
  · apply hu3
    have hn' : (n : ℂ) = -n₀ := by rw [← hn]; push_cast; ring
    rw [Metric.mem_ball, dist_eq_norm, hn',
      show -(n₀ : ℂ) * τ + m' - (-n₀ * τ + m) = ((m' - m : ℤ) : ℂ) by push_cast; ring,
      Complex.norm_intCast] at hu2
    have hmm : m' = m := by
      have : |((m' - m : ℤ) : ℝ)| < 1 := hu2
      have h3 : |m' - m| < 1 := by exact_mod_cast this
      have := abs_lt.1 h3
      omega
    rw [Set.mem_singleton_iff, hn', hmm]
  · exact hu1.2 (-n) hn m' (by push_cast; ring)

/-- `(u - u₀) L_{n₀}(u) → N_{n₀} / (-2πi)` at `u₀ = -n₀τ + m`. -/
private lemma tendsto_mul_lerchTerm_pole (n₀ m : ℤ) (v τ : ℂ) :
    Tendsto (fun u ↦ (u - (-n₀ * τ + m)) * lerchTerm n₀ u v τ) (𝓝[≠] (-n₀ * τ + m))
      (𝓝 ((-1 : ℂ) ^ n₀ * cexp (π * I * ((n₀ : ℂ) ^ 2 + n₀) * τ + 2 * π * I * n₀ * v) /
        -(2 * π * I))) := by
  set N := (-1 : ℂ) ^ n₀ * cexp (π * I * ((n₀ : ℂ) ^ 2 + n₀) * τ + 2 * π * I * n₀ * v)
  have hg0 : 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * (-n₀ * τ + m)) = 0 := by
    rw [show 2 * π * I * n₀ * τ + 2 * π * I * (-n₀ * τ + m) = (m : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have hg' : HasDerivAt (fun u : ℂ ↦ 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * u))
      (-(2 * π * I)) (-n₀ * τ + m) := by
    have := (((hasDerivAt_id (-n₀ * τ + (m : ℂ))).const_mul (2 * π * I)).const_add
      (2 * π * I * n₀ * τ)).cexp.const_sub 1
    refine this.congr_deriv ?_
    rw [show 2 * π * I * n₀ * τ + 2 * π * I * id (-n₀ * τ + (m : ℂ)) = (m : ℂ) * (2 * π * I) by
      simp only [id]; ring, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have hslope := hasDerivAt_iff_tendsto_slope.1 hg'
  have h2 : (-(2 * π * I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (tendsto_const_nhds.div hslope h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u - (-n₀ * τ + m) ≠ 0 := sub_ne_zero.2 hu
  simp only [Pi.div_apply]
  rw [slope_def_field, hg0, sub_zero]
  unfold lerchTerm
  rw [div_div_eq_mul_div]
  ring

/-- `(u - u₀) μ(u, v) → e^{πiu₀} N_{n₀} / (ϑ(v) (-2πi))` at `u₀ = -n₀τ + m`. -/
private lemma tendsto_mul_lerchMu_pole {v τ : ℂ} (hτ : 0 < τ.im) (n₀ m : ℤ) :
    Tendsto (fun u ↦ (u - (-n₀ * τ + m)) * lerchMu u v τ) (𝓝[≠] (-n₀ * τ + m))
      (𝓝 (cexp (π * I * (-n₀ * τ + m)) / jacobiTheta v τ *
        ((-1 : ℂ) ^ n₀ * cexp (π * I * ((n₀ : ℂ) ^ 2 + n₀) * τ + 2 * π * I * n₀ * v) /
          -(2 * π * I) + 0))) := by
  set u₀ : ℂ := -n₀ * τ + m
  have hE : Tendsto (fun u ↦ cexp (π * I * u) / jacobiTheta v τ) (𝓝[≠] u₀)
      (𝓝 (cexp (π * I * u₀) / jacobiTheta v τ)) :=
    ((by fun_prop : Continuous fun u : ℂ ↦ cexp (π * I * u) / jacobiTheta v τ).tendsto u₀).mono_left
      nhdsWithin_le_nhds
  have hc := ((lerchSeriesExcept_differentiableOn_u n₀ hτ v).differentiableAt
    (mem_lerchExcept_nhds hτ n₀ m v)).continuousAt
  have hR : Tendsto (fun u ↦ (u - u₀) * lerchSeriesExcept n₀ u v τ) (𝓝[≠] u₀) (𝓝 0) := by
    have hcont : ContinuousAt (fun u ↦ (u - u₀) * lerchSeriesExcept n₀ u v τ) u₀ :=
      (continuousAt_id.sub continuousAt_const).mul hc
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u₀}ᶜ))
    simpa using this
  refine (hE.mul ((tendsto_mul_lerchTerm_pole n₀ m v τ).add hR)).congr' ?_
  filter_upwards [eventually_not_mem_lattice hτ n₀ m] with u hu
  unfold lerchMu
  rw [lerchSeries_eq_term_add_except n₀ hτ hu]
  ring

/-- **Proposition 2.4.4(6)**. For `v ∉ Λ`, `u ↦ μ(u, v)` is meromorphic on `ℂ`. -/
theorem lerchMu_meromorphicOn {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) :
    MeromorphicOn (fun u ↦ lerchMu u v τ) univ := by
  intro x _
  have hdiffOn : DifferentiableOn ℂ (fun u ↦ lerchMu u v τ) (lattice τ)ᶜ := by
    unfold lerchMu
    exact ((by fun_prop : Differentiable ℂ fun u : ℂ ↦ cexp (π * I * u)).differentiableOn.div_const
      _).mul (lerchSeries_differentiableOn_u hτ v)
  have hopen : IsOpen (lattice τ)ᶜ := isOpen_lattice_compl hτ
  by_cases hx : x ∈ lattice τ
  · obtain ⟨n, m, rfl⟩ := hx
    have e : (n : ℂ) * τ + m = -((-n : ℤ) : ℂ) * τ + m := by push_cast; ring
    rw [e]
    set u₀ : ℂ := -((-n : ℤ) : ℂ) * τ + m
    refine ⟨2, ?_⟩
    have hd : ∀ᶠ z in 𝓝[≠] u₀, DifferentiableAt ℂ (fun z ↦ (z - u₀) ^ 2 • lerchMu z v τ) z := by
      filter_upwards [eventually_not_mem_lattice hτ (-n) m] with z hz
      exact ((differentiableAt_id.sub (differentiableAt_const _)).pow 2).smul
        ((hdiffOn z hz).differentiableAt (hopen.mem_nhds hz))
    have hc : ContinuousAt (fun z ↦ (z - u₀) ^ 2 • lerchMu z v τ) u₀ := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, sub_self,
        zero_pow two_ne_zero, zero_smul]
      have hp := tendsto_mul_lerchMu_pole (v := v) hτ (-n) m
      have hz : Tendsto (fun z : ℂ ↦ z - u₀) (𝓝[{u₀}ᶜ] u₀) (𝓝 (u₀ - u₀)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [sub_self] at hz
      have := hz.mul hp
      rw [zero_mul] at this
      refine this.congr fun z ↦ ?_
      simp only [smul_eq_mul, u₀]
      ring
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc
  · exact (hdiffOn.analyticAt (hopen.mem_nhds hx)).meromorphicAt

/-- Proposition 2.4.4(6): for `v ∉ Λ`, `u ↦ μ(u, v)` is holomorphic on `ℂ \ Λ`. -/
theorem lerchMu_differentiableOn_u {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) :
    DifferentiableOn ℂ (fun u ↦ lerchMu u v τ) (lattice τ)ᶜ := by
  unfold lerchMu
  exact ((by fun_prop : Differentiable ℂ fun u : ℂ ↦ cexp (π * I * u)).differentiableOn.div_const
    _).mul (lerchSeries_differentiableOn_u hτ v)

/-- Proposition 2.4.4(6): for `v ∉ Λ`, `u ↦ μ(u, v)` has a simple pole (nonzero residue)
at every `u₀ = nτ + m`. -/
theorem lerchMu_simple_pole {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) (n m : ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u ↦ (u - (n * τ + m)) * lerchMu u v τ)
      (𝓝[≠] (n * τ + m)) (𝓝 c) := by
  have hθ := jacobiTheta_ne_zero_of_not_mem hτ hv
  have e : (n : ℂ) * τ + m = -((-n : ℤ) : ℂ) * τ + m := by push_cast; ring
  rw [e]
  refine ⟨_, ?_, tendsto_mul_lerchMu_pole hτ (-n) m⟩
  rw [add_zero]
  refine mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) hθ) (div_ne_zero
    (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)) ?_)
  simp [Real.pi_ne_zero, I_ne_zero]

/-- Proposition 2.4.4(6): `lim_{u → 0} u μ(u, v) = (-1/(2πi)) / ϑ(v)`. -/
theorem lerchMu_residue_zero {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) :
    Tendsto (fun u ↦ u * lerchMu u v τ) (𝓝[≠] 0) (𝓝 (-1 / (2 * π * I) / jacobiTheta v τ)) := by
  have h := tendsto_mul_lerchMu_pole (v := v) hτ 0 0
  simp only [Int.cast_zero, neg_zero, zero_mul, add_zero, sub_zero, mul_zero, Complex.exp_zero,
    zpow_zero, one_mul, pow_two] at h
  convert h using 2
  field_simp

/-- Proposition 2.4.4(6): `μ` is jointly continuous on `(ℂ \ Λ)²`. -/
theorem lerchMu_continuousOn {τ : ℂ} (hτ : 0 < τ.im) :
    ContinuousOn (fun p : ℂ × ℂ ↦ lerchMu p.1 p.2 τ) ((lattice τ)ᶜ ×ˢ (lattice τ)ᶜ) := by
  unfold lerchMu
  have hL := (lerchSeries_continuousOn hτ).mono
    (prod_mono le_rfl (subset_univ (lattice τ)ᶜ))
  refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) ?_ ?_) hL
  · exact ((jacobiTheta_differentiable_z τ hτ).continuous.comp continuous_snd).continuousOn
  · exact fun p hp ↦ jacobiTheta_ne_zero_of_not_mem hτ hp.2

/-- Proposition 2.4.4(6): for `u ∉ Λ`, `v ↦ μ(u, v)` is holomorphic on `ℂ \ Λ`. -/
theorem lerchMu_differentiableOn_v {u τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) :
    DifferentiableOn ℂ (fun v ↦ lerchMu u v τ) (lattice τ)ᶜ := by
  unfold lerchMu
  refine DifferentiableOn.mul (DifferentiableOn.div (differentiableOn_const _)
    (jacobiTheta_differentiable_z τ hτ).differentiableOn
    fun v hv ↦ jacobiTheta_ne_zero_of_not_mem hτ hv) ?_
  exact (lerchSeries_differentiable_v hτ hu).differentiableOn

/-- Proposition 2.4.4(6): `μ` is holomorphic along every line `z ↦ (u + z, v + z)` while it
stays in `(ℂ \ Λ)²`. -/
theorem lerchMu_differentiableOn_diag {τ : ℂ} (hτ : 0 < τ.im) (u v : ℂ) :
    DifferentiableOn ℂ (fun z ↦ lerchMu (u + z) (v + z) τ)
      {z | u + z ∉ lattice τ ∧ v + z ∉ lattice τ} := by
  unfold lerchMu
  refine DifferentiableOn.mul (DifferentiableOn.div (by fun_prop)
    ((jacobiTheta_differentiable_z τ hτ).comp
      (by fun_prop : Differentiable ℂ fun z : ℂ ↦ v + z)).differentiableOn
    fun z hz ↦ jacobiTheta_ne_zero_of_not_mem hτ hz.2) ?_
  exact (lerchSeries_differentiableOn_diag hτ u v).mono fun z hz ↦ hz.1

/-! ### Proof of Proposition 2.4.4(7): the entire function `ϑ(w) e^{πiw} L(w, c + w)` -/

/-- `h_c(w) = ϑ(w) e^{πiw} L(w, c + w)`; for `w ∉ Λ` this is `ϑ(w) ϑ(c + w) μ(w, c + w)`. -/
private noncomputable def lerchH (c τ w : ℂ) : ℂ :=
  jacobiTheta w τ * cexp (π * I * w) * lerchSeries w (c + w) τ

private lemma differentiableAt_lerchH {c τ w : ℂ} (hτ : 0 < τ.im) (hw : w ∉ lattice τ) :
    DifferentiableAt ℂ (lerchH c τ) w := by
  have hopen : IsOpen {z : ℂ | 0 + z ∉ lattice τ} :=
    (isOpen_lattice_compl hτ).preimage (by fun_prop)
  have hL := (lerchSeries_differentiableOn_diag hτ 0 c).differentiableAt
    (hopen.mem_nhds (by simpa using hw))
  simp only [zero_add] at hL
  exact (((jacobiTheta_differentiable_z τ hτ) w).mul (by fun_prop)).mul hL

/-- Near every point, all other points are off the lattice. -/
private lemma eventually_not_mem_lattice' {τ : ℂ} (hτ : 0 < τ.im) (w₀ : ℂ) :
    ∀ᶠ w in 𝓝[≠] w₀, w ∉ lattice τ := by
  by_cases hw : w₀ ∈ lattice τ
  · obtain ⟨n, m, rfl⟩ := hw
    have e : (n : ℂ) * τ + m = -((-n : ℤ) : ℂ) * τ + m := by push_cast; ring
    rw [e]; exact eventually_not_mem_lattice hτ (-n) m
  · exact nhdsWithin_le_nhds ((isOpen_lattice_compl hτ).mem_nhds hw)

/-- The limit of `h_c` at a lattice point `w₀ = -n₀τ + m`. -/
private lemma tendsto_lerchH {c τ : ℂ} (hτ : 0 < τ.im) (n₀ m : ℤ) :
    Tendsto (lerchH c τ) (𝓝[≠] (-n₀ * τ + m))
      (𝓝 (cexp (π * I * (-n₀ * τ + m)) *
        (deriv (fun w ↦ jacobiTheta w τ) (-n₀ * τ + m) *
          ((-1 : ℂ) ^ n₀ * cexp (π * I * ((n₀ : ℂ) ^ 2 + n₀) * τ +
            2 * π * I * n₀ * (c + (-n₀ * τ + m)))) / -(2 * π * I) + 0))) := by
  set w₀ : ℂ := -n₀ * τ + m with hw₀
  set N : ℂ → ℂ := fun v ↦
    (-1 : ℂ) ^ n₀ * cexp (π * I * ((n₀ : ℂ) ^ 2 + n₀) * τ + 2 * π * I * n₀ * v) with hN
  have hθ0 : jacobiTheta w₀ τ = 0 :=
    (jacobiTheta_eq_zero_iff w₀ τ hτ).2 ⟨-n₀, m, by rw [hw₀]; push_cast; ring⟩
  have hθs := hasDerivAt_iff_tendsto_slope.1
    (jacobiTheta_differentiable_z τ hτ w₀).hasDerivAt
  have hg0 : 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * w₀) = 0 := by
    rw [hw₀, show 2 * π * I * n₀ * τ + 2 * π * I * (-n₀ * τ + m) = (m : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have hg' : HasDerivAt (fun w : ℂ ↦ 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * w))
      (-(2 * π * I)) w₀ := by
    have := (((hasDerivAt_id w₀).const_mul (2 * π * I)).const_add
      (2 * π * I * n₀ * τ)).cexp.const_sub 1
    refine this.congr_deriv ?_
    have : cexp (2 * π * I * n₀ * τ + 2 * π * I * id w₀) = 1 := by
      rw [id, ← sub_eq_zero, ← neg_sub, hg0, neg_zero]
    rw [this]; ring
  have hgs := hasDerivAt_iff_tendsto_slope.1 hg'
  have h2 : (-(2 * π * I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hNc : Tendsto (fun w ↦ N (c + w)) (𝓝[≠] w₀) (𝓝 (N (c + w₀))) :=
    ((by fun_prop : Continuous fun w ↦ N (c + w)).tendsto w₀).mono_left nhdsWithin_le_nhds
  have hA : Tendsto (fun w ↦ jacobiTheta w τ * lerchTerm n₀ w (c + w) τ) (𝓝[≠] w₀)
      (𝓝 (deriv (fun w ↦ jacobiTheta w τ) w₀ * N (c + w₀) / -(2 * π * I))) := by
    refine ((hθs.mul hNc).div hgs h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - w₀ ≠ 0 := sub_ne_zero.2 hw
    simp only [Pi.div_apply, slope_def_field, hθ0, hg0, sub_zero]
    unfold lerchTerm
    simp only [N]
    by_cases hg : 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * w) = 0
    · rw [hg]; simp
    · field_simp
  have hB : Tendsto (fun w ↦ jacobiTheta w τ * lerchSeriesExcept n₀ w (c + w) τ) (𝓝[≠] w₀)
      (𝓝 0) := by
    have hset : {p : ℂ × ℂ | (p.1, p.2, τ) ∈ lerchDomainExcept n₀} ∈ 𝓝 (w₀, c + w₀) :=
      ((isOpen_lerchDomainExcept n₀).preimage (by fun_prop)).mem_nhds
        ((lerchDomain_subset_except n₀).2 τ hτ m (c + w₀))
    have hcont : ContinuousAt (fun w ↦ lerchSeriesExcept n₀ w (c + w) τ) w₀ :=
      ContinuousAt.comp (f := fun w : ℂ ↦ (w, c + w)) (x := w₀)
        ((lerchSeriesExcept_continuousOn n₀ hτ).continuousAt hset) (by fun_prop)
    have h0 : Tendsto (fun w ↦ jacobiTheta w τ * lerchSeriesExcept n₀ w (c + w) τ) (𝓝 w₀)
        (𝓝 (jacobiTheta w₀ τ * lerchSeriesExcept n₀ w₀ (c + w₀) τ)) :=
      ((jacobiTheta_differentiable_z τ hτ).continuous.continuousAt (x := w₀)).mul hcont
    rw [hθ0, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hE : Tendsto (fun w : ℂ ↦ cexp (π * I * w)) (𝓝[≠] w₀) (𝓝 (cexp (π * I * w₀))) :=
    ((by fun_prop : Continuous fun w : ℂ ↦ cexp (π * I * w)).tendsto w₀).mono_left
      nhdsWithin_le_nhds
  refine (hE.mul (hA.add hB)).congr' ?_
  filter_upwards [eventually_not_mem_lattice hτ n₀ m] with w hw
  unfold lerchH
  rw [lerchSeries_eq_term_add_except n₀ hτ hw]
  ring

/-- The entire extension of `h_c`: its limit at every point. -/
private noncomputable def lerchHext (c τ w : ℂ) : ℂ := limUnder (𝓝[≠] w) (lerchH c τ)

private lemma tendsto_lerchHext {c τ : ℂ} (hτ : 0 < τ.im) (w₀ : ℂ) :
    Tendsto (lerchH c τ) (𝓝[≠] w₀) (𝓝 (lerchHext c τ w₀)) := by
  by_cases hw : w₀ ∈ lattice τ
  · obtain ⟨n, m, rfl⟩ := hw
    have e : (n : ℂ) * τ + m = -((-n : ℤ) : ℂ) * τ + m := by push_cast; ring
    rw [e]
    exact tendsto_nhds_limUnder ⟨_, tendsto_lerchH hτ (-n) m⟩
  · exact tendsto_nhds_limUnder ⟨_, ((differentiableAt_lerchH hτ hw).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds⟩

private lemma lerchHext_eq {c τ w : ℂ} (hτ : 0 < τ.im) (hw : w ∉ lattice τ) :
    lerchHext c τ w = lerchH c τ w :=
  tendsto_nhds_unique (tendsto_lerchHext hτ w)
    (((differentiableAt_lerchH hτ hw).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

private lemma differentiable_lerchHext {c τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (lerchHext c τ) := by
  intro w₀
  have hd : ∀ᶠ w in 𝓝[≠] w₀, DifferentiableAt ℂ (lerchHext c τ) w := by
    filter_upwards [eventually_not_mem_lattice' hτ w₀] with w hw
    refine (differentiableAt_lerchH (c := c) hτ hw).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lattice_compl hτ).mem_nhds hw] with z hz
    exact lerchHext_eq hτ hz
  have hc : ContinuousAt (lerchHext c τ) w₀ := by
    rw [← continuousWithinAt_compl_self]
    refine (tendsto_lerchHext hτ w₀).congr' ?_
    filter_upwards [eventually_not_mem_lattice' hτ w₀] with w hw
    exact (lerchHext_eq hτ hw).symm
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc
    ).differentiableAt

private lemma lerchH_add_one (c τ w : ℂ) (hτ : 0 < τ.im) : lerchH c τ (w + 1) = lerchH c τ w := by
  unfold lerchH
  rw [jacobiTheta_add_one w τ hτ, show c + (w + 1) = (c + w) + 1 by ring, lerchSeries_add_one_right,
    lerchSeries_add_one_left, show π * I * (w + 1) = π * I * w + π * I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

private lemma lerchH_add_tau (c τ w : ℂ) (hτ : 0 < τ.im) :
    lerchH c τ (w + τ) = cexp (-2 * π * I * τ - 2 * π * I * (2 * w + c)) * lerchH c τ w := by
  unfold lerchH
  rw [jacobiTheta_add_tau w τ hτ, show c + (w + τ) = (c + w) + τ by ring,
    lerchSeries_add_tau_add_tau]
  have e : cexp (-π * I * τ - 2 * π * I * w) * cexp (π * I * (w + τ)) *
      cexp (-2 * π * I * τ - 2 * π * I * (c + w)) =
      cexp (-2 * π * I * τ - 2 * π * I * (2 * w + c)) * cexp (π * I * w) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (jacobiTheta w τ * lerchSeries w (c + w) τ) * e

/-- Transport of a punctured limit under a translation. -/
private lemma tendsto_comp_add_nhdsNE (a w : ℂ) :
    Tendsto (fun z : ℂ ↦ z + a) (𝓝[≠] w) (𝓝[≠] (w + a)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_id.add continuous_const).tendsto w).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with z hz; exact fun h ↦ hz (add_right_cancel h))

private lemma lerchHext_add_one {c τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    lerchHext c τ (w + 1) = lerchHext c τ w := by
  have h1 := (tendsto_lerchHext (c := c) hτ (w + 1)).comp (tendsto_comp_add_nhdsNE 1 w)
  have h1' : Tendsto (lerchH c τ) (𝓝[≠] w) (𝓝 (lerchHext c τ (w + 1))) :=
    h1.congr fun z ↦ lerchH_add_one c τ z hτ
  exact tendsto_nhds_unique h1' (tendsto_lerchHext hτ w)

private lemma lerchHext_add_tau {c τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    lerchHext c τ (w + τ) = cexp (-2 * π * I * τ - 2 * π * I * (2 * w + c)) * lerchHext c τ w := by
  have h1 := (tendsto_lerchHext (c := c) hτ (w + τ)).comp (tendsto_comp_add_nhdsNE τ w)
  have h1' : Tendsto (fun z ↦ cexp (-2 * π * I * τ - 2 * π * I * (2 * z + c)) * lerchH c τ z)
      (𝓝[≠] w) (𝓝 (lerchHext c τ (w + τ))) :=
    h1.congr fun z ↦ lerchH_add_tau c τ z hτ
  have h2 : Tendsto (fun z ↦ cexp (-2 * π * I * τ - 2 * π * I * (2 * z + c)) * lerchH c τ z)
      (𝓝[≠] w) (𝓝 (cexp (-2 * π * I * τ - 2 * π * I * (2 * w + c)) * lerchHext c τ w)) :=
    (((by fun_prop : Continuous fun z : ℂ ↦ cexp (-2 * π * I * τ - 2 * π * I * (2 * z + c))).tendsto
      w).mono_left nhdsWithin_le_nhds).mul (tendsto_lerchHext hτ w)
  exact tendsto_nhds_unique h1' h2

/-- For every `b` there is `a ∉ Λ` with `b + a ∉ Λ` (take `a = τ/3` or `a = 2τ/3`). -/
private lemma exists_off_lattice {τ : ℂ} (hτ : 0 < τ.im) (b : ℂ) :
    ∃ a : ℂ, a ∉ lattice τ ∧ b + a ∉ lattice τ := by
  have hτ0 : τ.im ≠ 0 := hτ.ne'
  -- `tτ ∈ b + Λ` forces `b.im / τ.im + t ∈ ℤ`
  have key : ∀ (t : ℝ) (b : ℂ), b + (t : ℂ) * τ ∈ lattice τ → ∃ n : ℤ, b.im / τ.im + t = n := by
    rintro t b ⟨n, m, h⟩
    refine ⟨n, ?_⟩
    have := congrArg Complex.im h
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_re,
      intCast_im] at this
    field_simp
    linarith
  have third : ∀ n : ℤ, (1 / 3 : ℝ) ≠ n := fun n h ↦ by
    have : (3 * n : ℝ) = 1 := by rw [← h]; norm_num
    have : 3 * n = 1 := by exact_mod_cast this
    omega
  have twothird : ∀ n : ℤ, (2 / 3 : ℝ) ≠ n := fun n h ↦ by
    have : (3 * n : ℝ) = 2 := by rw [← h]; norm_num
    have : 3 * n = 2 := by exact_mod_cast this
    omega
  by_cases h1 : b + ((1 / 3 : ℝ) : ℂ) * τ ∈ lattice τ
  · refine ⟨((2 / 3 : ℝ) : ℂ) * τ, fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨n, hn⟩ := key (2 / 3) 0 (by simpa using h)
      simp at hn; exact twothird n hn
    · obtain ⟨n, hn⟩ := key _ _ h1
      obtain ⟨n', hn'⟩ := key _ _ h
      exact third (n' - n) (by push_cast; linarith)
  · refine ⟨((1 / 3 : ℝ) : ℂ) * τ, fun h ↦ ?_, h1⟩
    obtain ⟨n, hn⟩ := key (1 / 3) 0 (by simpa using h)
    simp at hn; exact third n (by rw [one_div]; exact hn)

private lemma neg_mem_lattice {τ x : ℂ} (h : -x ∈ lattice τ) : x ∈ lattice τ := by
  obtain ⟨n, m, hx⟩ := h
  exact ⟨-n, -m, by push_cast; linear_combination -hx⟩

/-- **Proposition 2.4.4(7)**. For `u, v, u + z, v + z ∉ Λ`,
`μ(u + z, v + z) - μ(u, v) = (1/(2πi)) ϑ'(0) ϑ(u + v + z) ϑ(z) /
(ϑ(u) ϑ(v) ϑ(u + z) ϑ(v + z))`. -/
theorem lerchMu_add_add_sub {u v z τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) (huz : u + z ∉ lattice τ) (hvz : v + z ∉ lattice τ) :
    lerchMu (u + z) (v + z) τ - lerchMu u v τ =
      1 / (2 * π * I) *
        (deriv (fun w ↦ jacobiTheta w τ) 0 * jacobiTheta (u + v + z) τ * jacobiTheta z τ /
          (jacobiTheta u τ * jacobiTheta v τ * jacobiTheta (u + z) τ *
            jacobiTheta (v + z) τ)) := by
  set c := v - u with hc
  set θ : ℂ → ℂ := fun w ↦ jacobiTheta w τ with hθdef
  have hθd : Differentiable ℂ θ := jacobiTheta_differentiable_z τ hτ
  have hθ0 : θ 0 = 0 := (jacobiTheta_eq_zero_iff 0 τ hτ).2 ⟨0, 0, by simp⟩
  have hθu := jacobiTheta_ne_zero_of_not_mem hτ hu
  have hθv := jacobiTheta_ne_zero_of_not_mem hτ hv
  set μ₀ := lerchMu u v τ
  set C := cexp (-2 * π * I * τ - 2 * π * I * (u + v)) with hCdef
  have hC : C ≠ 0 := Complex.exp_ne_zero _
  -- the three elements of `V₂(C)`
  set F : ℂ → ℂ := fun w ↦ lerchHext c τ (u + w) - θ (u + w) * θ (v + w) * μ₀ with hF
  set D : ℂ → ℂ := fun w ↦ θ w * θ (u + v + w) with hD
  obtain ⟨a, ha, ha'⟩ := exists_off_lattice hτ (-(u + v))
  set D₂ : ℂ → ℂ := fun w ↦ θ (w + a) * θ (w + (u + v - a)) with hD₂
  have shift1 : ∀ x : ℂ, θ (x + 1) = -θ x := fun x ↦ jacobiTheta_add_one x τ hτ
  have shiftτ : ∀ x : ℂ, θ (x + τ) = -cexp (-π * I * τ - 2 * π * I * x) * θ x :=
    fun x ↦ jacobiTheta_add_tau x τ hτ
  have hmem : ∀ G : ℂ → ℂ, Differentiable ℂ G → (∀ w, G (w + 1) = G w) →
      (∀ w, G (w + τ) = C * cexp (-2 * π * I * ((2 : ℤ) : ℂ) * w) * G w) →
      G ∈ quasiPeriodicSpace τ C 2 := fun G h1 h2 h3 ↦ ⟨h1, h2, h3⟩
  have hFm : F ∈ quasiPeriodicSpace τ C 2 := by
    refine hmem F ?_ (fun w ↦ ?_) (fun w ↦ ?_)
    · exact ((differentiable_lerchHext hτ).comp (by fun_prop)).sub
        (((hθd.comp (by fun_prop)).mul (hθd.comp (by fun_prop))).mul (differentiable_const _))
    · simp only [hF]
      rw [show u + (w + 1) = (u + w) + 1 by ring, show v + (w + 1) = (v + w) + 1 by ring,
        lerchHext_add_one hτ, shift1, shift1]
      ring
    · simp only [hF]
      rw [show u + (w + τ) = (u + w) + τ by ring, show v + (w + τ) = (v + w) + τ by ring,
        lerchHext_add_tau hτ, shiftτ, shiftτ]
      have e1 : cexp (-2 * π * I * τ - 2 * π * I * (2 * (u + w) + c)) =
          C * cexp (-2 * π * I * ((2 : ℤ) : ℂ) * w) := by
        rw [hCdef, ← Complex.exp_add]; congr 1; rw [hc]; push_cast; ring
      have e2 : -cexp (-π * I * τ - 2 * π * I * (u + w)) *
          -cexp (-π * I * τ - 2 * π * I * (v + w)) =
          C * cexp (-2 * π * I * ((2 : ℤ) : ℂ) * w) := by
        rw [neg_mul_neg, hCdef, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [e1]
      linear_combination (-(θ (u + w) * θ (v + w) * μ₀)) * e2
  have hDm : D ∈ quasiPeriodicSpace τ C 2 := by
    refine hmem D (hθd.mul (hθd.comp (by fun_prop))) (fun w ↦ ?_) (fun w ↦ ?_)
    · simp only [hD]; rw [shift1, show u + v + (w + 1) = (u + v + w) + 1 by ring, shift1]; ring
    · simp only [hD]
      rw [shiftτ, show u + v + (w + τ) = (u + v + w) + τ by ring, shiftτ]
      have e : -cexp (-π * I * τ - 2 * π * I * w) * -cexp (-π * I * τ - 2 * π * I * (u + v + w)) =
          C * cexp (-2 * π * I * ((2 : ℤ) : ℂ) * w) := by
        rw [neg_mul_neg, hCdef, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (θ w * θ (u + v + w)) * e
  have hD₂m : D₂ ∈ quasiPeriodicSpace τ C 2 := by
    refine hmem D₂ ((hθd.comp (by fun_prop)).mul (hθd.comp (by fun_prop))) (fun w ↦ ?_)
      (fun w ↦ ?_)
    · simp only [hD₂]
      rw [show w + 1 + a = (w + a) + 1 by ring, show w + 1 + (u + v - a) = (w + (u + v - a)) + 1 by
        ring, shift1, shift1]; ring
    · simp only [hD₂]
      rw [show w + τ + a = (w + a) + τ by ring,
        show w + τ + (u + v - a) = (w + (u + v - a)) + τ by ring, shiftτ, shiftτ]
      have e : -cexp (-π * I * τ - 2 * π * I * (w + a)) *
          -cexp (-π * I * τ - 2 * π * I * (w + (u + v - a))) =
          C * cexp (-2 * π * I * ((2 : ℤ) : ℂ) * w) := by
        rw [neg_mul_neg, hCdef, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (θ (w + a) * θ (w + (u + v - a))) * e
  -- values at `0`
  have hF0 : F 0 = 0 := by
    simp only [hF, add_zero]
    rw [lerchHext_eq hτ hu]
    unfold lerchH
    simp only [μ₀, hc, lerchMu]
    rw [show v - u + u = v by ring]
    field_simp
    ring
  have hD0 : D 0 = 0 := by simp only [hD, hθ0, zero_mul]
  have hD₂0 : D₂ 0 ≠ 0 := by
    simp only [hD₂, zero_add]
    refine mul_ne_zero (jacobiTheta_ne_zero_of_not_mem hτ ha) (jacobiTheta_ne_zero_of_not_mem hτ ?_)
    exact fun h ↦ ha' (neg_mem_lattice (by rw [show -(-(u + v) + a) = u + v - a by ring]; exact h))
  obtain ⟨z₁, hz₁, hz₁'⟩ := exists_off_lattice hτ (u + v)
  have hDz₁ : D z₁ ≠ 0 := by
    simp only [hD]
    exact mul_ne_zero (jacobiTheta_ne_zero_of_not_mem hτ hz₁)
      (jacobiTheta_ne_zero_of_not_mem hτ hz₁')
  -- linear algebra in `V₂(C)`, `dim ≤ 2`
  obtain ⟨hfd, hrank⟩ := quasiPeriodicSpace_finrank_le hτ hC (m := 2) (by norm_num)
  set x : quasiPeriodicSpace τ C 2 := ⟨D, hDm⟩
  set y : quasiPeriodicSpace τ C 2 := ⟨D₂, hD₂m⟩
  have hli : LinearIndependent ℂ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' := congrArg Subtype.val hst
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, x, y] at hst'
    have h0 := congrFun hst' 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hD0, mul_zero,
      zero_add] at h0
    have ht : t = 0 := (mul_eq_zero.1 h0).resolve_right hD₂0
    have h1 := congrFun hst' z₁
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ht, zero_mul,
      add_zero] at h1
    exact ⟨(mul_eq_zero.1 h1).resolve_right hDz₁, ht⟩
  have hspan : Submodule.span ℂ (Set.range ![x, y]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h2
    have h3 := Submodule.finrank_le (Submodule.span ℂ (Set.range ![x, y]))
    omega
  have hFspan : (⟨F, hFm⟩ : quasiPeriodicSpace τ C 2) ∈ Submodule.span ℂ (Set.range ![x, y]) := by
    rw [hspan]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hFspan
  obtain ⟨α, β, hαβ⟩ := hFspan
  have hαβ' : ∀ w, α * D w + β * D₂ w = F w := fun w ↦ by
    have := congrFun (congrArg Subtype.val hαβ) w
    simpa [x, y] using this
  have hβ : β = 0 := by
    have := hαβ' 0
    rw [hD0, hF0, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right hD₂0
  -- value at `-u`
  have hFu : F (-u) = deriv θ 0 / -(2 * π * I) := by
    simp only [hF, add_neg_cancel, hθ0, zero_mul, sub_zero]
    have h := tendsto_lerchH (c := c) hτ 0 0
    simp only [Int.cast_zero, neg_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero,
      zpow_zero, one_mul, pow_two] at h
    have := tendsto_nhds_unique (tendsto_lerchHext (c := c) hτ 0) h
    rw [this]
    simp [hθdef]
  have hDu : D (-u) = -(θ u * θ v) := by
    simp only [hD, show u + v + -u = v by ring]
    rw [show θ (-u) = -θ u from jacobiTheta_neg u τ hτ]; ring
  have hα : α = deriv θ 0 / (2 * π * I * (θ u * θ v)) := by
    have := hαβ' (-u)
    rw [hβ, zero_mul, add_zero, hDu, hFu] at this
    have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hθu' : θ u ≠ 0 := hθu
    have hθv' : θ v ≠ 0 := hθv
    field_simp at this ⊢
    linear_combination -this
  -- conclusion at `z`
  have hFz := hαβ' z
  rw [hβ, zero_mul, add_zero, hα] at hFz
  simp only [hF, hD] at hFz
  rw [lerchHext_eq hτ huz] at hFz
  unfold lerchH at hFz
  rw [show c + (u + z) = v + z by rw [hc]; ring] at hFz
  have hθuz := jacobiTheta_ne_zero_of_not_mem hτ huz
  have hθvz := jacobiTheta_ne_zero_of_not_mem hτ hvz
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  simp only [μ₀, lerchMu] at hFz ⊢
  simp only [hθdef] at hFz ⊢
  field_simp at hFz ⊢
  linear_combination -hFz

/-- **Proposition 2.4.4(8)**. `μ(v, u) = μ(u, v)`. -/
theorem lerchMu_symm {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : lerchMu v u τ = lerchMu u v τ := by
  have h7 := lerchMu_add_add_sub (z := -u - v) hτ hu hv
    (by rw [show u + (-u - v) = -v by ring]; exact fun h ↦ hv (neg_mem_lattice h))
    (by rw [show v + (-u - v) = -u by ring]; exact fun h ↦ hu (neg_mem_lattice h))
  have hθ0 : jacobiTheta 0 τ = 0 := (jacobiTheta_eq_zero_iff 0 τ hτ).2 ⟨0, 0, by simp⟩
  rw [show u + v + (-u - v) = 0 by ring, hθ0, show u + (-u - v) = -v by ring,
    show v + (-u - v) = -u by ring] at h7
  simp only [mul_zero, zero_mul, zero_div] at h7
  rw [lerchMu_neg_neg hτ hv hu] at h7
  linear_combination h7

/-! ## Row 2.4.5 (`p1:prop:mu-mod`) -/

private lemma lerchSeries_tau_add_one (u v τ : ℂ) :
    lerchSeries u v (τ + 1) = lerchSeries u v τ := by
  unfold lerchSeries lerchTerm
  refine tsum_congr fun n ↦ ?_
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have hk' : ((n : ℂ) ^ 2 + n) = ((k + k : ℤ) : ℂ) := by rw [← hk]; push_cast; ring
  rw [show π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) + 2 * π * I * n * v =
      (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) + (k : ℂ) * (2 * π * I) by
      rw [show π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) = π * I * ((n : ℂ) ^ 2 + n) * τ +
        π * I * ((n : ℂ) ^ 2 + n) by ring, hk']; push_cast; ring,
    Complex.exp_add (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v),
    Complex.exp_int_mul_two_pi_mul_I, mul_one,
    show 2 * π * I * n * (τ + 1) + 2 * π * I * u = (2 * π * I * n * τ + 2 * π * I * u) +
      (n : ℂ) * (2 * π * I) by ring,
    Complex.exp_add (2 * π * I * n * τ + 2 * π * I * u), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma im_neg_one_div_pos'' {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hτ (normSq_pos.2 hτ0)

/-- `u/τ ∈ ℤ(-1/τ) + ℤ` iff `u ∈ ℤτ + ℤ`. -/
private lemma div_mem_lattice_S {τ u : ℂ} (hτ0 : τ ≠ 0) :
    u / τ ∈ lattice (-1 / τ) ↔ u ∈ lattice τ := by
  constructor
  · rintro ⟨n, m, h⟩
    refine ⟨m, -n, ?_⟩
    field_simp at h
    push_cast; linear_combination h
  · rintro ⟨n, m, h⟩
    refine ⟨-m, n, ?_⟩
    rw [h]; field_simp; push_cast; ring

/-- The function `H(u, v)` of the proof of Proposition 2.4.5(2). -/
private noncomputable def lerchHS (τ u v : ℂ) : ℂ :=
  1 / sqrtBranch (-I * τ) * cexp (π * I * (u - v) ^ 2 / τ) * lerchMu (u / τ) (v / τ) (-1 / τ) +
    lerchMu u v τ

/-- Step 1: `H(u + z, v + z) = H(u, v)`. -/
private lemma lerchHS_add {τ u v z : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) (huz : u + z ∉ lattice τ) (hvz : v + z ∉ lattice τ) :
    lerchHS τ (u + z) (v + z) = lerchHS τ u v := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hσ := im_neg_one_div_pos'' hτ
  have nm : ∀ w, w ∉ lattice τ → w / τ ∉ lattice (-1 / τ) := fun w hw h ↦
    hw ((div_mem_lattice_S hτ0).1 h)
  have h7σ := lerchMu_add_add_sub (z := z / τ) hσ (nm u hu) (nm v hv)
    (by rw [← add_div]; exact nm _ huz) (by rw [← add_div]; exact nm _ hvz)
  have h7τ := lerchMu_add_add_sub hτ hu hv huz hvz
  simp only [← add_div] at h7σ
  set s := sqrtBranch (-I * τ)
  have hs2 : s ^ 2 = -I * τ := sqrtBranch_sq _
  have hs0 : s ≠ 0 := sqrtBranch_ne_zero (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)
  set c₀ := -I * s with hc₀
  have hc₀2 : c₀ ^ 2 = I * τ := by rw [hc₀, mul_pow, neg_sq, I_sq, hs2]; ring
  set κ : ℂ → ℂ := fun w ↦ c₀ * cexp (π * I * w ^ 2 / τ)
  have hθS : ∀ w, jacobiTheta (w / τ) (-1 / τ) = κ w * jacobiTheta w τ := fun w ↦
    jacobiTheta_S w τ hτ
  have hdS := deriv_jacobiTheta_zero_S τ hτ
  rw [hθS, hθS, hθS, hθS, hθS, hθS, hdS] at h7σ
  -- `κ(u + v + z) κ(z) (iτ) e^{πi(u - v)²/τ} = κ(u) κ(v) κ(u + z) κ(v + z)`
  have hK : κ (u + v + z) * κ z * (I * τ) * cexp (π * I * (u - v) ^ 2 / τ) =
      κ u * κ v * κ (u + z) * κ (v + z) := by
    simp only [κ]
    have e : cexp (π * I * (u + v + z) ^ 2 / τ) * cexp (π * I * z ^ 2 / τ) *
        cexp (π * I * (u - v) ^ 2 / τ) = cexp (π * I * u ^ 2 / τ) * cexp (π * I * v ^ 2 / τ) *
          cexp (π * I * (u + z) ^ 2 / τ) * cexp (π * I * (v + z) ^ 2 / τ) := by
      simp only [← Complex.exp_add]; congr 1; field_simp; ring
    linear_combination c₀ ^ 2 * (I * τ) * e -
      c₀ ^ 2 * cexp (π * I * u ^ 2 / τ) * cexp (π * I * v ^ 2 / τ) *
        cexp (π * I * (u + z) ^ 2 / τ) * cexp (π * I * (v + z) ^ 2 / τ) * hc₀2
  set E := cexp (π * I * (u - v) ^ 2 / τ)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hc00 : c₀ ≠ 0 := mul_ne_zero (by simp) hs0
  have hκ0 : ∀ w, κ w ≠ 0 := fun w ↦ mul_ne_zero hc00 (Complex.exp_ne_zero _)
  have hθ : ∀ w, w ∉ lattice τ → jacobiTheta w τ ≠ 0 := fun w hw h ↦
    hw ((jacobiTheta_eq_zero_iff w τ hτ).1 h)
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hIτ : I * τ ≠ 0 := mul_ne_zero I_ne_zero hτ0
  set K4 := κ u * κ v * κ (u + z) * κ (v + z)
  have hK40 : K4 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hκ0 u) (hκ0 v)) (hκ0 _)) (hκ0 _)
  have hfac : E * κ (u + v + z) * κ z * K4⁻¹ = (I * τ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [show E * κ (u + v + z) * κ z * K4⁻¹ * (I * τ) =
      (κ (u + v + z) * κ z * (I * τ) * E) * K4⁻¹ by ring, hK, mul_inv_cancel₀ hK40]
  set T := 1 / (2 * π * I) *
    (deriv (fun w ↦ jacobiTheta w τ) 0 * jacobiTheta (u + v + z) τ * jacobiTheta z τ /
      (jacobiTheta u τ * jacobiTheta v τ * jacobiTheta (u + z) τ * jacobiTheta (v + z) τ))
  have key : E * (lerchMu ((u + z) / τ) ((v + z) / τ) (-1 / τ) - lerchMu (u / τ) (v / τ) (-1 / τ)) =
      -s * (lerchMu (u + z) (v + z) τ - lerchMu u v τ) := by
    rw [h7σ, h7τ]
    calc _ = (E * κ (u + v + z) * κ z * K4⁻¹) * (-I * τ * s) * T := by
            simp only [K4, T]; ring
      _ = (I * τ)⁻¹ * (-I * τ * s) * T := by rw [hfac]
      _ = -s * T := by field_simp
  unfold lerchHS
  rw [show u + z - (v + z) = u - v by ring, show sqrtBranch (-I * τ) = s from rfl]
  rw [show 1 / s * E * lerchMu ((u + z) / τ) ((v + z) / τ) (-1 / τ) + lerchMu (u + z) (v + z) τ =
      1 / s * (E * (lerchMu ((u + z) / τ) ((v + z) / τ) (-1 / τ) -
        lerchMu (u / τ) (v / τ) (-1 / τ))) + (lerchMu (u + z) (v + z) τ - lerchMu u v τ) +
      (1 / s * E * lerchMu (u / τ) (v / τ) (-1 / τ) + lerchMu u v τ) by ring, key,
    show 1 / s * (-s * (lerchMu (u + z) (v + z) τ - lerchMu u v τ)) =
      -(lerchMu (u + z) (v + z) τ - lerchMu u v τ) by field_simp]
  ring

private lemma add_one_not_mem {u τ : ℂ} (hu : u ∉ lattice τ) : u + 1 ∉ lattice τ := by
  rintro ⟨n, m, h⟩; exact hu ⟨n, m - 1, by push_cast; linear_combination h⟩

private lemma add_tau_not_mem' {u τ : ℂ} (hu : u ∉ lattice τ) : u + τ ∉ lattice τ := by
  rintro ⟨n, m, h⟩; exact hu ⟨n - 1, m, by push_cast; linear_combination h⟩

/-- `h̃(w) = 2i H(w + v₀, v₀)` for any admissible `v₀` (Step 1). -/
private noncomputable def hTilde (τ w : ℂ) : ℂ :=
  2 * I * lerchHS τ (w + Classical.epsilon fun a : ℂ ↦ a ∉ lattice τ ∧ w + a ∉ lattice τ)
    (Classical.epsilon fun a : ℂ ↦ a ∉ lattice τ ∧ w + a ∉ lattice τ)

private lemma hTilde_eq {τ w v : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) (hwv : w + v ∉ lattice τ) :
    hTilde τ w = 2 * I * lerchHS τ (w + v) v := by
  have hspec := Classical.epsilon_spec (p := fun a : ℂ ↦ a ∉ lattice τ ∧ w + a ∉ lattice τ)
    (exists_off_lattice hτ w)
  set a := Classical.epsilon fun a : ℂ ↦ a ∉ lattice τ ∧ w + a ∉ lattice τ
  unfold hTilde
  rw [← lerchHS_add (z := v - a) hτ hspec.2 hspec.1
    (by rw [show w + a + (v - a) = w + v by ring]; exact hwv)
    (by rw [show a + (v - a) = v by ring]; exact hv)]
  rw [show w + a + (v - a) = w + v by ring, show a + (v - a) = v by ring]

private lemma differentiable_hTilde {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (hTilde τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hσ := im_neg_one_div_pos'' hτ
  intro w₀
  obtain ⟨v, hv, hwv⟩ := exists_off_lattice hτ w₀
  have hopen : IsOpen {w : ℂ | w + v ∉ lattice τ} :=
    (isOpen_lattice_compl hτ).preimage (by fun_prop)
  have heq : hTilde τ =ᶠ[𝓝 w₀] fun w ↦ 2 * I * lerchHS τ (w + v) v := by
    filter_upwards [hopen.mem_nhds hwv] with w hw
    exact hTilde_eq hτ hv hw
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  unfold lerchHS
  have h1 : DifferentiableAt ℂ (fun w ↦ lerchMu ((w + v) / τ) (v / τ) (-1 / τ)) w₀ := by
    have hvσ : v / τ ∉ lattice (-1 / τ) := fun h ↦ hv ((div_mem_lattice_S hτ0).1 h)
    have hmem : (w₀ + v) / τ ∈ (lattice (-1 / τ))ᶜ := fun h ↦ hwv ((div_mem_lattice_S hτ0).1 h)
    have hf : DifferentiableAt ℂ (fun w : ℂ ↦ (w + v) / τ) w₀ := by fun_prop
    exact (show DifferentiableAt ℂ (fun u ↦ lerchMu u (v / τ) (-1 / τ))
        ((fun w : ℂ ↦ (w + v) / τ) w₀)
      from (lerchMu_differentiableOn_u hσ hvσ).differentiableAt
        ((isOpen_lattice_compl hσ).mem_nhds hmem)).comp w₀ hf
  have h2 : DifferentiableAt ℂ (fun w ↦ lerchMu (w + v) v τ) w₀ := by
    have hf : DifferentiableAt ℂ (fun w : ℂ ↦ w + v) w₀ := by fun_prop
    exact (show DifferentiableAt ℂ (fun u ↦ lerchMu u v τ) ((fun w : ℂ ↦ w + v) w₀)
      from (lerchMu_differentiableOn_u hτ hv).differentiableAt
        ((isOpen_lattice_compl hτ).mem_nhds hwv)).comp w₀ hf
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (π * I * (w + v - v) ^ 2 / τ)) w₀ := by
    fun_prop
  exact (differentiableAt_const _).mul
    ((((differentiableAt_const _).mul hexp).mul h1).add h2)

private lemma hTilde_E1 {τ : ℂ} (hτ : 0 < τ.im) : MordellE1 (hTilde τ) τ := by
  intro w
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hσ := im_neg_one_div_pos'' hτ
  obtain ⟨v, hv, hwv⟩ := exists_off_lattice hτ w
  have hw1v : w + 1 + v ∉ lattice τ := by
    rw [show w + 1 + v = (w + v) + 1 by ring]; exact add_one_not_mem hwv
  rw [hTilde_eq hτ hv hwv, hTilde_eq hτ hv hw1v]
  unfold lerchHS
  have nm : ∀ x, x ∉ lattice τ → x / τ ∉ lattice (-1 / τ) := fun x hx h ↦
    hx ((div_mem_lattice_S hτ0).1 h)
  have hμ1 : lerchMu (w + 1 + v) v τ = -lerchMu (w + v) v τ := by
    rw [show w + 1 + v = (w + v) + 1 by ring]; exact lerchMu_add_one_left hτ hwv hv
  have h3 := lerchMu_add_tau_left hσ (nm _ hw1v) (nm v hv)
  rw [show (w + 1 + v) / τ + -1 / τ = (w + v) / τ by field_simp; ring] at h3
  set s := sqrtBranch (-I * τ)
  have hs0 : s ≠ 0 := sqrtBranch_ne_zero (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)
  set μσ0 := lerchMu ((w + v) / τ) (v / τ) (-1 / τ)
  set μσ1 := lerchMu ((w + 1 + v) / τ) (v / τ) (-1 / τ)
  have e1 : cexp (π * I * (w + 1 + v - v) ^ 2 / τ) *
      cexp (-2 * π * I * ((w + 1 + v) / τ - v / τ) - π * I * (-1 / τ)) =
      cexp (π * I * (w + v - v) ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have e2 : cexp (π * I * (w + 1 + v - v) ^ 2 / τ) *
      cexp (-π * I * ((w + 1 + v) / τ - v / τ) - π * I * (-1 / τ) / 4) =
      cexp (π * I * (w + 1 / 2) ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [hμ1]
  linear_combination (2 * I * (1 / s) * cexp (π * I * (w + 1 + v - v) ^ 2 / τ)) * h3 -
    (2 * I * (1 / s) * μσ0) * e1 + (2 * I * (1 / s) * (-I)) * e2 +
    (-2 * (1 / s) * cexp (π * I * (w + 1 / 2) ^ 2 / τ)) * I_sq

private lemma hTilde_E2 {τ : ℂ} (hτ : 0 < τ.im) : MordellE2 (hTilde τ) τ := by
  intro w
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hσ := im_neg_one_div_pos'' hτ
  obtain ⟨v, hv, hwv⟩ := exists_off_lattice hτ w
  have hwτv : w + τ + v ∉ lattice τ := by
    rw [show w + τ + v = (w + v) + τ by ring]; exact add_tau_not_mem' hwv
  rw [hTilde_eq hτ hv hwv, hTilde_eq hτ hv hwτv]
  unfold lerchHS
  have nm : ∀ x, x ∉ lattice τ → x / τ ∉ lattice (-1 / τ) := fun x hx h ↦
    hx ((div_mem_lattice_S hτ0).1 h)
  have hμσ : lerchMu ((w + τ + v) / τ) (v / τ) (-1 / τ) =
      -lerchMu ((w + v) / τ) (v / τ) (-1 / τ) := by
    rw [show (w + τ + v) / τ = (w + v) / τ + 1 by field_simp; ring]
    exact lerchMu_add_one_left hσ (nm _ hwv) (nm v hv)
  have h3 := lerchMu_add_tau_left hτ hwv hv
  rw [show w + v - v = w by ring] at h3
  rw [show w + τ + v = w + v + τ by ring] at hμσ ⊢
  rw [hμσ]
  set s := sqrtBranch (-I * τ)
  have e1 : cexp (-2 * π * I * w - π * I * τ) * cexp (π * I * (w + v + τ - v) ^ 2 / τ) =
      cexp (π * I * (w + v - v) ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  linear_combination (2 * I) * h3 +
    (-(2 * I) * (1 / s) * lerchMu ((w + v) / τ) (v / τ) (-1 / τ)) * e1 +
    (-2 * cexp (-π * I * w - π * I * τ / 4)) * I_sq

/-- **Proposition 2.4.5(1)** (`p1:prop:mu-mod`, Zwegers 1.5).
`μ(u, v; τ + 1) = e^{-πi/4} μ(u, v; τ)`. -/
theorem lerchMu_tau_add_one {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) :
    lerchMu u v (τ + 1) = cexp (-π * I / 4) * lerchMu u v τ := by
  unfold lerchMu
  rw [lerchSeries_tau_add_one, jacobiTheta_tau_add_one v τ hτ]
  have he : cexp (-π * I / 4) * cexp (π * I / 4) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have he0 : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  rw [show cexp (π * I * u) / (cexp (π * I / 4) * jacobiTheta v τ) * lerchSeries u v τ =
      (cexp (-π * I / 4) * cexp (π * I / 4)) *
        (cexp (π * I * u) / (cexp (π * I / 4) * jacobiTheta v τ) * lerchSeries u v τ) by
      rw [he, one_mul]]
  field_simp

/-- **Proposition 2.4.5(2)** (Zwegers 1.5).
`(1/√(-iτ)) e^{πi(u - v)²/τ} μ(u/τ, v/τ; -1/τ) + μ(u, v; τ) = (1/(2i)) h(u - v; τ)`. -/
theorem lerchMu_S {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) :
    1 / sqrtBranch (-I * τ) * cexp (π * I * (u - v) ^ 2 / τ) * lerchMu (u / τ) (v / τ) (-1 / τ) +
        lerchMu u v τ =
      1 / (2 * I) * mordellH (u - v) τ := by
  have hU := mordellH_unique τ hτ (hTilde τ) (differentiable_hTilde hτ) (hTilde_E1 hτ)
    (hTilde_E2 hτ)
  have h := congrFun hU (u - v)
  rw [hTilde_eq hτ hv (by rw [show u - v + v = u by ring]; exact hu),
    show u - v + v = u by ring] at h
  unfold lerchHS at h
  rw [← h]
  field_simp

end MockTheta.LerchSums
