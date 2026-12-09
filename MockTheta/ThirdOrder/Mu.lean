import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Defs

/-!
# `g₃` in terms of Zwegers' `μ`

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.2 Hecke-type (Appell–Lerch) representations (second half: Lemma
`p2:lem:appellPF` through Corollary `p2:cor:collapse`).

The Appell partial-fraction identity, the splitting of the sum for `g₃` modulo `3`, the expression of
`g₃` through Zwegers' `μ`, the shift law of `μ` along the lattice, and the collapse to a single `μ`.
`μ(u, v; τ)` is `MockTheta.LerchSums.lerchMu u v τ` and `ϑ(z; τ)` is `MockTheta.LerchSums.jacobiTheta z τ`.

## Main declarations
* `MockTheta.ThirdOrder.appell_partialFraction` — Lemma `p2:lem:appellPF`.
* `MockTheta.ThirdOrder.g3_cube_split` — Lemma `p2:lem:cubesplit` (summands `cubeSplitTerm`).
* `MockTheta.ThirdOrder.g3_eq_mu` — Theorem `p2:thm:g3mu`.
* `MockTheta.ThirdOrder.lerchMu_shift` — Lemma `p2:lem:mushift` (with `lerchShiftEps`, `lerchShiftTheta`).
* `MockTheta.ThirdOrder.g3_collapse_to_mu` — Corollary `p2:cor:collapse`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.2.15`, `3.2.16`, `3.2.17`,
`3.2.18`, `3.2.19`.
-/

namespace MockTheta.ThirdOrder

open Complex Real
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)
open MockTheta.LerchSums (lerchMu jacobiTheta lattice)

/-! ### Row 3.2.15: Classical Appell partial-fraction identity (`p2:lem:appellPF`) -/

section AppellPF
open Filter Topology
open MockTheta.LerchSums (lerchSeries lerchSeriesExcept lerchTerm)

/-- Small nonzero `v` are not lattice points. -/
private lemma not_mem_lattice_of_small {τ v : ℂ} (hτ : 0 < τ.im) (hv0 : v ≠ 0)
    (hv : ‖v‖ < min 1 τ.im) : v ∉ lattice τ := by
  rintro ⟨n, m, rfl⟩
  have him : |((n : ℂ) * τ + m).im| < τ.im :=
    lt_of_le_of_lt (abs_im_le_norm _) (lt_of_lt_of_le hv (min_le_right _ _))
  have hre : |((n : ℂ) * τ + m).re| < 1 :=
    lt_of_le_of_lt (abs_re_le_norm _) (lt_of_lt_of_le hv (min_le_left _ _))
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
  rcases eq_or_ne n 0 with rfl | hn
  · have hre' : |(m : ℝ)| < 1 := by simpa using hre
    have : m = 0 := by
      rw [abs_lt] at hre'
      have h2 : (-1 : ℤ) < m := by exact_mod_cast hre'.1
      have h3 : m < 1 := by exact_mod_cast hre'.2
      omega
    exact hv0 (by simp [this])
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    rw [abs_mul] at him
    have : τ.im ≤ |(n : ℝ)| * |τ.im| := by
      rw [abs_of_pos hτ]; nlinarith
    linarith

/-- `L(u, 0; τ) = -e^{-πiu} ϑ'(0) / (2πi ϑ(u))`, the `v → 0` limit of `μ(u, v) = μ(v, u)`. -/
private lemma lerchSeries_v_zero {u τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) :
    lerchSeries u 0 τ =
      -cexp (-π * I * u) * deriv (fun z ↦ jacobiTheta z τ) 0 / (2 * π * I * jacobiTheta u τ) := by
  set θ : ℂ → ℂ := fun z ↦ jacobiTheta z τ with hθdef
  have hθu : θ u ≠ 0 := fun h ↦ hu ((LerchSums.jacobiTheta_eq_zero_iff u τ hτ).1 h)
  have hθ0 : θ 0 = 0 := (LerchSums.jacobiTheta_eq_zero_iff 0 τ hτ).2 ⟨0, 0, by simp⟩
  have hθd : Differentiable ℂ θ := LerchSums.jacobiTheta_differentiable_z τ hτ
  set g : ℂ → ℂ := fun v ↦ 1 - cexp (2 * π * I * v) with hgdef
  have hg0 : g 0 = 0 := by simp [hgdef]
  have hgd : HasDerivAt g (-(2 * π * I)) 0 := by
    have h1 : HasDerivAt (fun v : ℂ ↦ 2 * π * I * v) (2 * π * I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)
    have h2 := h1.cexp
    simp only [mul_zero, Complex.exp_zero, one_mul] at h2
    simpa [hgdef] using h2.const_sub 1
  have hsθ := (hasDerivAt_iff_tendsto_slope).1 (hθd 0).hasDerivAt
  have hsg := (hasDerivAt_iff_tendsto_slope).1 hgd
  have hratio : Tendsto (fun v ↦ θ v / g v) (𝓝[≠] 0) (𝓝 (deriv θ 0 / -(2 * π * I))) := by
    refine (hsθ.div hsg (by simp [Real.pi_ne_zero])).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : v ≠ 0 := hv
    rw [Pi.div_apply, slope_def_field, slope_def_field, hθ0, hg0, sub_zero, sub_zero, sub_zero,
      div_div_div_cancel_right₀ hv']
  -- continuity of `L^{(0)}(v, u)` at `v = 0`
  have hS : ∀ v : ℂ, ‖v‖ < τ.im → (v, u, τ) ∈ LerchSums.lerchDomainExcept 0 := by
    intro v hv
    refine ⟨hτ, fun n hn m h ↦ ?_⟩
    have him := congrArg Complex.im h
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : |v.im| < τ.im := lt_of_le_of_lt (abs_im_le_norm v) hv
    have h3 : |v.im| = |(n : ℝ)| * τ.im := by
      rw [show v.im = -((n : ℝ) * τ.im) by linarith, abs_neg, abs_mul, abs_of_pos hτ]
    nlinarith
  have hcontE : ContinuousAt (fun v ↦ lerchSeriesExcept 0 v u τ) 0 := by
    have hc := LerchSums.lerchSeriesExcept_continuousOn 0 hτ
    have hmaps : Set.MapsTo (fun v : ℂ ↦ (v, u)) (Metric.ball 0 τ.im)
        {p : ℂ × ℂ | (p.1, p.2, τ) ∈ LerchSums.lerchDomainExcept 0} :=
      fun v hv ↦ hS v (mem_ball_zero_iff.1 hv)
    have hc' := hc.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
    exact hc'.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hτ))
  have hE : Tendsto (fun v ↦ θ v * lerchSeriesExcept 0 v u τ) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hθd.continuous.tendsto 0).mul hcontE.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa [hθ0] using this
  have hexp : Tendsto (fun v : ℂ ↦ cexp (π * I * v)) (𝓝[≠] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun v : ℂ ↦ cexp (π * I * v)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa using this
  have hR : Tendsto (fun v ↦ cexp (-π * I * u) / θ u * cexp (π * I * v) *
      (θ v / g v + θ v * lerchSeriesExcept 0 v u τ)) (𝓝[≠] 0)
      (𝓝 (cexp (-π * I * u) / θ u * 1 * (deriv θ 0 / -(2 * π * I) + 0))) :=
    (tendsto_const_nhds.mul hexp).mul (hratio.add hE)
  have hL : Tendsto (fun v ↦ lerchSeries u v τ) (𝓝[≠] 0) (𝓝 (lerchSeries u 0 τ)) :=
    ((LerchSums.lerchSeries_differentiable_v hτ hu).continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hev : ∀ᶠ v in 𝓝[≠] (0 : ℂ), lerchSeries u v τ = cexp (-π * I * u) / θ u *
      cexp (π * I * v) * (θ v / g v + θ v * lerchSeriesExcept 0 v u τ) := by
    have hball : Metric.ball (0 : ℂ) (min 1 τ.im) ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min one_pos hτ))
    filter_upwards [self_mem_nhdsWithin, hball] with v hv0 hvb
    have hv0' : v ≠ 0 := hv0
    have hvl : v ∉ lattice τ := not_mem_lattice_of_small hτ hv0' (by simpa using hvb)
    have hθv : θ v ≠ 0 := fun h ↦ hvl ((LerchSums.jacobiTheta_eq_zero_iff v τ hτ).1 h)
    have hsymm := LerchSums.lerchMu_symm hτ hu hvl
    simp only [LerchSums.lerchMu] at hsymm
    rw [LerchSums.lerchSeries_eq_term_add_except 0 hτ hvl] at hsymm
    have hterm : lerchTerm 0 v u τ = 1 / g v := by
      simp [lerchTerm, hgdef]
    rw [hterm] at hsymm
    have hgv : g v ≠ 0 := by
      intro h
      have h1 : cexp (2 * π * I * v) = 1 := by simp only [hgdef] at h; linear_combination -h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      apply hvl
      refine ⟨0, n, ?_⟩
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      simp only [Int.cast_zero, zero_mul, zero_add]
      apply mul_left_cancel₀ h2
      linear_combination hn
    have he : cexp (π * I * u) * cexp (-π * I * u) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    change cexp (π * I * v) / θ u * (1 / g v + lerchSeriesExcept 0 v u τ) =
      cexp (π * I * u) / θ v * lerchSeries u v τ at hsymm
    have hL' : lerchSeries u v τ =
        cexp (-π * I * u) * θ v * (cexp (π * I * u) / θ v * lerchSeries u v τ) := by
      rw [show cexp (-π * I * u) * θ v * (cexp (π * I * u) / θ v * lerchSeries u v τ) =
        (cexp (π * I * u) * cexp (-π * I * u)) * lerchSeries u v τ by field_simp, he, one_mul]
    rw [hL', ← hsymm]
    field_simp
  have := tendsto_nhds_unique hL (hR.congr' (hev.mono fun _ h ↦ h.symm))
  rw [this]
  have hθu' : jacobiTheta u τ ≠ 0 := hθu
  simp only [hθdef]
  field_simp
  ring

private lemma tri_cast (n : ℤ) : (((n * (n + 1) / 2 : ℤ)) : ℂ) = n * (n + 1) / 2 := by
  have h2 : (2 : ℤ) ∣ n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (n + 1), by rw [hk]; ring⟩
    · exact ⟨n * (k + 1), by rw [hk]; ring⟩
  rw [Int.cast_div h2 (by norm_num)]; push_cast; ring

end AppellPF

/-- **Lemma 3.2.15** (`p2:lem:appellPF`). For `0 < |R| < 1`, `w ∈ ℂ^×`, `w ∉ R^ℤ`,
`∑_{n ∈ ℤ} (-1)^n R^{n(n+1)/2} / (1 - wR^n) = (R;R)_∞² / ((w;R)_∞ (R/w;R)_∞)`. -/
theorem appell_partialFraction {R w : ℂ} (hR0 : 0 < ‖R‖) (hR1 : ‖R‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ n : ℤ, w ≠ R ^ n) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * R ^ (n * (n + 1) / 2) / (1 - w * R ^ n))
      (qPochhammerInf R R ^ 2 / (qPochhammerInf w R * qPochhammerInf (R / w) R)) := by
  have hR : R ≠ 0 := norm_pos_iff.1 hR0
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set τ := Complex.log R / (2 * π * I) with hτdef
  set u := Complex.log w / (2 * π * I) with hudef
  have hRτ : cexp (2 * π * I * τ) = R := by rw [hτdef, mul_div_cancel₀ _ hpi, Complex.exp_log hR]
  have hwu : cexp (2 * π * I * u) = w := by rw [hudef, mul_div_cancel₀ _ hpi, Complex.exp_log hw0]
  have hτ : 0 < τ.im := by
    have hlog : Real.log ‖R‖ < 0 := Real.log_neg hR0 hR1
    simp [hτdef, Complex.div_im, Complex.log_re, Complex.normSq_apply]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlog (by positivity)) (by positivity)
  have hu : u ∉ lattice τ := by
    rintro ⟨n, m, hnm⟩
    apply hw n
    rw [← hwu, hnm, ← hRτ, ← Complex.exp_int_mul,
      show 2 * π * I * ((n : ℂ) * τ + m) = n * (2 * π * I * τ) + m * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  clear_value τ u
  -- the summands are `LerchSums`'s `L_n(u, 0; τ)`
  have hterm : ∀ n : ℤ, (-1 : ℂ) ^ n * R ^ (n * (n + 1) / 2) / (1 - w * R ^ n) =
      LerchSums.lerchTerm n u 0 τ := by
    intro n
    have e1 : ((n * (n + 1) / 2 : ℤ) : ℂ) * (2 * π * I * τ) =
        π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * 0 := by rw [tri_cast]; ring
    have e2 : cexp (2 * π * I * u) * cexp (n * (2 * π * I * τ)) =
        cexp (2 * π * I * n * τ + 2 * π * I * u) := by rw [← Complex.exp_add]; ring_nf
    rw [LerchSums.lerchTerm, ← hRτ, ← hwu, ← Complex.exp_int_mul, ← Complex.exp_int_mul, e1, e2]
  have hS := (LerchSums.lerchSeries_summable (v := 0) hτ hu).of_norm.hasSum
  simp only [← hterm] at hS
  convert hS using 1
  -- evaluate `L(u, 0; τ)`
  rw [show (∑' n : ℤ, (-1 : ℂ) ^ n * R ^ (n * (n + 1) / 2) / (1 - w * R ^ n)) = LerchSums.lerchSeries u 0 τ
    from tsum_congr hterm, lerchSeries_v_zero hτ hu, LerchSums.deriv_jacobiTheta_zero_eq_eta_cube τ hτ,
    LerchSums.jacobiTheta_triple_product u τ hτ, LerchSums.eta, hRτ, hwu]
  have hmA := MockTheta.BaileyChain.multipliable_qPochhammerInf R hR1
  have hmB := MockTheta.BaileyChain.multipliable_qPochhammerInf w hR1
  have hmC := MockTheta.BaileyChain.multipliable_qPochhammerInf (R / w) hR1
  have hP : ∏' n : ℕ, (1 - R ^ (n + 1)) = qPochhammerInf R R :=
    tprod_congr fun n ↦ by rw [pow_succ']
  have htri : ∏' n : ℕ, ((1 - R ^ (n + 1)) * (1 - w * R ^ n) * (1 - w⁻¹ * R ^ (n + 1))) =
      qPochhammerInf R R * qPochhammerInf w R * qPochhammerInf (R / w) R := by
    rw [MockTheta.BaileyChain.qPochhammerInf, MockTheta.BaileyChain.qPochhammerInf,
      MockTheta.BaileyChain.qPochhammerInf, ← hmA.tprod_mul hmB, ← (hmA.mul hmB).tprod_mul hmC]
    refine tprod_congr fun n ↦ ?_
    rw [pow_succ']; ring
  rw [hP, htri]
  have hPne := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hR1
  have hAne : qPochhammerInf w R ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_ne_zero hR1 fun k h ↦
    hw (-(k : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left h)
  have hBne : qPochhammerInf (R / w) R ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_ne_zero hR1 fun k h ↦
    hw ((k + 1 : ℕ) : ℤ) (by
      rw [zpow_natCast, pow_succ']; field_simp at h; linear_combination -h)
  have hE3 : cexp (2 * π * I * τ / 24) ^ 3 = cexp (π * I * τ / 4) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, hE3]
  have hE : cexp (π * I * τ / 4) ≠ 0 := Complex.exp_ne_zero _
  have hF : cexp (-π * I * u) ≠ 0 := Complex.exp_ne_zero _
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]

/-! ### Row 3.2.16: Cube splitting of `g₃` (`p2:lem:cubesplit`) -/

/-- Summand of `T_j = ∑_{n ∈ ℤ} (-1)^n Q^{3n(n+1)/2} Q^{jn} / (1 - ζ³ Q^{3n})` (`p2:lem:cubesplit`). -/
noncomputable def cubeSplitTerm (ζ Q : ℂ) (j : ℕ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) * Q ^ ((j : ℤ) * n) / (1 - ζ ^ 3 * Q ^ (3 * n))

private lemma cube_exp_ge (n : ℤ) (j : ℕ) (hj : j < 3) :
    (|n| - 3 : ℤ) ≤ 3 * n * (n + 1) / 2 + (j : ℤ) * n := by
  have h2 : (2 : ℤ) ∣ 3 * n * (n + 1) := by
    have : (2 : ℤ) ∣ n * (n + 1) := by
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; ring⟩
      · exact ⟨n * (k + 1), by rw [hk]; ring⟩
    obtain ⟨m, hm⟩ := this; exact ⟨3 * m, by rw [mul_assoc, hm]; ring⟩
  obtain ⟨m, hm⟩ := h2
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hj' : (j : ℤ) ≤ 2 := by omega
  have hj0 : (0 : ℤ) ≤ j := by positivity
  rcases le_or_gt 0 n with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]
    have hjn : 0 ≤ (2 - (j : ℤ)) * (-n) := mul_nonneg (by omega) (by omega)
    rcases (show n = -1 ∨ n ≤ -2 by omega) with rfl | h2
    · omega
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ -(n + 1) by omega) (show (0:ℤ) ≤ -(n + 2) by omega)]

/-- Eventually (cofinite) `‖1 - w Q^{3n}‖ ≥ 1/2`. -/
private lemma cube_den_ge {Q w : ℂ} (hq0 : 0 < ‖Q‖) (hq1 : ‖Q‖ < 1) (hw0 : w ≠ 0) :
    ∀ᶠ n : ℤ in Filter.cofinite, (1 / 2 : ℝ) ≤ ‖1 - w * Q ^ (3 * n)‖ := by
  set r := ‖Q‖
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < min (1 / (2 * ‖w‖)) (‖w‖ / 2) by
    positivity) hq1
  refine Filter.eventually_cofinite.2 ((Set.finite_Ioo (-(N : ℤ)) N).subset fun n hn ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hn
  simp only [Set.mem_Ioo]
  by_contra hout
  have hr3 : ∀ m : ℕ, N ≤ m → r ^ (3 * m) ≤ r ^ N := fun m hm ↦
    pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  rcases le_or_gt (N : ℤ) n with h | h
  · have hn0 : 0 ≤ n := le_trans (by positivity) h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    have hmN : N ≤ m := by exact_mod_cast h
    have h1 : ‖w * Q ^ (3 * (m : ℤ))‖ ≤ 1 / 2 := by
      rw [show (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, norm_mul, zpow_natCast,
        norm_pow]
      have h' : r ^ N < 1 / (2 * ‖w‖) := lt_of_lt_of_le hN (min_le_left _ _)
      calc ‖w‖ * r ^ (3 * m) ≤ ‖w‖ * (1 / (2 * ‖w‖)) :=
            mul_le_mul_of_nonneg_left ((hr3 m hmN).trans h'.le) hwn.le
        _ = 1 / 2 := by field_simp
    have := norm_sub_norm_le (1 : ℂ) (w * Q ^ (3 * (m : ℤ)))
    rw [norm_one] at this; linarith
  · have hnN : n ≤ -(N : ℤ) := by
      by_contra h'; exact hout ⟨by omega, h⟩
    have hn0 : n ≤ 0 := le_trans hnN (by simp)
    obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hn0
    subst hm
    have hmN : N ≤ m := by omega
    have h1 : 2 ≤ ‖w * Q ^ (3 * -(m : ℤ))‖ := by
      rw [show (3 * -(m : ℤ)) = -((3 * m : ℕ) : ℤ) by push_cast; ring, norm_mul, zpow_neg,
        zpow_natCast, norm_inv, norm_pow]
      have h' : r ^ N < ‖w‖ / 2 := lt_of_lt_of_le hN (min_le_right _ _)
      have hrm : 0 < r ^ (3 * m) := pow_pos hq0 _
      rw [← div_eq_mul_inv, le_div_iff₀ hrm]; nlinarith [hr3 m hmN]
    have := norm_sub_norm_le (w * Q ^ (3 * -(m : ℤ))) (1 : ℂ)
    rw [norm_one, norm_sub_rev] at this; linarith

/-- The series `T_j` converge absolutely (part of row 3.2.16). -/
theorem cubeSplitTerm_summable {ζ Q : ℂ} (hq0 : 0 < ‖Q‖) (hq1 : ‖Q‖ < 1) (hζ0 : ζ ≠ 0)
    {j : ℕ} (hj : j < 3) : Summable (fun n : ℤ ↦ ‖cubeSplitTerm ζ Q j n‖) := by
  set r := ‖Q‖ with hr
  have hgeo : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hq0.le hq1
  have hmaj : Summable (fun n : ℤ ↦ 2 * r⁻¹ ^ 3 * r ^ n.natAbs) := by
    refine Summable.mul_left _ (Summable.of_nat_of_neg ?_ ?_)
    · simpa using hgeo
    · simpa using hgeo
  refine Summable.of_norm_bounded_eventually hmaj ?_
  filter_upwards [cube_den_ge hq0 hq1 (pow_ne_zero 3 hζ0)] with n hn
  rw [norm_norm]
  have hE : r ^ (3 * n * (n + 1) / 2) * r ^ ((j : ℤ) * n) ≤ r⁻¹ ^ 3 * r ^ n.natAbs := by
    rw [← zpow_add₀ hq0.ne']
    calc r ^ (3 * n * (n + 1) / 2 + (j : ℤ) * n) ≤ r ^ (|n| - 3) :=
          zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (cube_exp_ge n j hj)
      _ = r⁻¹ ^ 3 * r ^ n.natAbs := by
          rw [zpow_sub₀ hq0.ne', Int.abs_eq_natAbs, zpow_natCast]
          simp only [zpow_ofNat, inv_pow]; ring
  unfold cubeSplitTerm
  rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
    norm_zpow]
  have hpos : 0 < ‖1 - ζ ^ 3 * Q ^ (3 * n)‖ := by linarith
  rw [div_le_iff₀ hpos, ← hr]
  nlinarith [mul_nonneg (mul_nonneg (pow_pos (inv_pos.2 hq0) 3).le (pow_pos hq0 n.natAbs).le)
    (by linarith : (0:ℝ) ≤ 2 * ‖1 - ζ ^ 3 * Q ^ (3 * n)‖ - 1)]


/-- **Lemma 3.2.16** (`p2:lem:cubesplit`). Let `σ ∈ ℍ`, `α ∈ ℂ`, `Q = e^{2πiσ}`, `ζ = e^{2πiα}`,
`R = Q³`, `w = ζ³`, with `w ∉ R^ℤ`. Then the three series `T_j` (`j = 0, 1, 2`) converge absolutely
and `(Q;Q)_∞ g₃(ζ; Q) = ∑_{j=0}^{2} ζ^j T_j`. -/
theorem g3_cube_split {σ α : ℂ} (hσ : 0 < σ.im)
    (hw : ∀ n : ℤ, cexp (2 * π * I * α) ^ 3 ≠ (cexp (2 * π * I * σ) ^ 3) ^ n) :
    (∀ j < 3, Summable (fun n : ℤ ↦
      ‖cubeSplitTerm (cexp (2 * π * I * α)) (cexp (2 * π * I * σ)) j n‖)) ∧
    qPochhammerInf (cexp (2 * π * I * σ)) (cexp (2 * π * I * σ)) *
        g3 (cexp (2 * π * I * α)) (cexp (2 * π * I * σ)) =
      ∑ j ∈ Finset.range 3, cexp (2 * π * I * α) ^ j *
        ∑' n : ℤ, cubeSplitTerm (cexp (2 * π * I * α)) (cexp (2 * π * I * σ)) j n := by
  set Q := cexp (2 * π * I * σ) with hQ
  set ζ := cexp (2 * π * I * α) with hζ
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖Q‖ < 1 := by
    rw [hQ, Complex.norm_exp, Real.exp_lt_one_iff]; simp; nlinarith [Real.pi_pos]
  have hq0 : 0 < ‖Q‖ := norm_pos_iff.2 hQ0
  have hS : ∀ j < 3, Summable (fun n : ℤ ↦ ‖cubeSplitTerm ζ Q j n‖) := fun j hj ↦
    cubeSplitTerm_summable hq0 hq1 hζ0 hj
  refine ⟨hS, ?_⟩
  have hpoch : qPochhammerInf Q Q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have hterm : ∀ n : ℤ, g3Term ζ Q n = ∑ j ∈ Finset.range 3, ζ ^ j * cubeSplitTerm ζ Q j n := by
    intro n
    have h3 : Q ^ (3 * n) = (Q ^ n) ^ 3 := by rw [mul_comm, zpow_mul]; norm_cast
    have hj : ∀ j : ℕ, Q ^ ((j : ℤ) * n) = (Q ^ n) ^ j := fun j ↦ by
      rw [mul_comm, zpow_mul, zpow_natCast]
    have hden3 : 1 - ζ ^ 3 * (Q ^ n) ^ 3 ≠ 0 := by
      intro h
      apply hw (-n)
      have : ζ ^ 3 * (Q ^ n) ^ 3 = 1 := by linear_combination -h
      rw [zpow_neg, ← zpow_natCast Q 3, ← zpow_mul,
        show ((3 : ℕ) : ℤ) * n = 3 * n by norm_cast, h3]
      exact eq_inv_of_mul_eq_one_left this
    have hden1 : 1 - ζ * Q ^ n ≠ 0 := by
      intro h; apply hden3
      linear_combination (1 + ζ * Q ^ n + (ζ * Q ^ n) ^ 2) * h
    simp only [g3Term, cubeSplitTerm, h3, hj, Finset.sum_range_succ, Finset.sum_range_zero]
    field_simp
    ring
  unfold g3
  rw [← mul_assoc, mul_one_div_cancel hpoch, one_mul, tsum_congr hterm,
    Summable.tsum_finsetSum (fun j hj ↦ ((hS j (Finset.mem_range.1 hj)).of_norm).mul_left _)]
  exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_left

/-! ### Row 3.2.17: `g₃` in terms of `μ` (`p2:thm:g3mu`) -/

private lemma tri3_cast (n : ℤ) :
    (((3 * n * (n + 1) / 2 : ℤ)) : ℂ) = 3 * n * (n + 1) / 2 := by
  have h2 : (2 : ℤ) ∣ 3 * n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨3 * k * (n + 1), by rw [hk]; ring⟩
    · exact ⟨3 * n * (k + 1), by rw [hk]; ring⟩
  rw [Int.cast_div h2 (by norm_num)]; push_cast; ring

private lemma tri3_eq (n : ℤ) : 3 * n * (n + 1) / 2 = 3 * (n * (n + 1) / 2) := by
  have h2 : (2 : ℤ) ∣ n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (n + 1), by rw [hk]; ring⟩
    · exact ⟨n * (k + 1), by rw [hk]; ring⟩
  obtain ⟨k, hk⟩ := h2
  rw [show 3 * n * (n + 1) = 2 * (3 * k) by rw [mul_assoc, hk]; ring, hk,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- **Theorem 3.2.17** (`p2:thm:g3mu`). Let `σ ∈ ℍ`, `α ∈ ℂ`, `Q = e^{2πiσ}`, `ζ = e^{2πiα}`,
`R = Q³`, `w = ζ³`, with `w ∉ R^ℤ`. Then
`(Q;Q)_∞ g₃(ζ; Q) = (R;R)_∞² / ((w;R)_∞ (R/w;R)_∞)
   + e^{-3πiα} ϑ(σ; 3σ) [ζ μ(3α, σ; 3σ) + ζ² e^{-πiσ} μ(3σ - 3α, σ; 3σ)]`. -/
theorem g3_eq_mu {σ α : ℂ} (hσ : 0 < σ.im)
    (hw : ∀ n : ℤ, cexp (2 * π * I * α) ^ 3 ≠ (cexp (2 * π * I * σ) ^ 3) ^ n) :
    qPochhammerInf (cexp (2 * π * I * σ)) (cexp (2 * π * I * σ)) *
        g3 (cexp (2 * π * I * α)) (cexp (2 * π * I * σ)) =
      qPochhammerInf (cexp (2 * π * I * σ) ^ 3) (cexp (2 * π * I * σ) ^ 3) ^ 2 /
          (qPochhammerInf (cexp (2 * π * I * α) ^ 3) (cexp (2 * π * I * σ) ^ 3) *
            qPochhammerInf (cexp (2 * π * I * σ) ^ 3 / cexp (2 * π * I * α) ^ 3)
              (cexp (2 * π * I * σ) ^ 3)) +
        cexp (-3 * π * I * α) * jacobiTheta σ (3 * σ) *
          (cexp (2 * π * I * α) * lerchMu (3 * α) σ (3 * σ) +
            cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) *
              lerchMu (3 * σ - 3 * α) σ (3 * σ)) := by
  obtain ⟨-, hsplit⟩ := g3_cube_split hσ hw
  rw [hsplit]
  set Q := cexp (2 * π * I * σ) with hQ
  set ζ := cexp (2 * π * I * α) with hζ
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖Q‖ < 1 := by
    rw [hQ, Complex.norm_exp, Real.exp_lt_one_iff]; simp; nlinarith [Real.pi_pos]
  have hq0 : 0 < ‖Q‖ := norm_pos_iff.2 hQ0
  have hQk : ∀ k : ℤ, cexp ((k : ℂ) * (2 * π * I * σ)) = Q ^ k := fun k ↦ by
    rw [hQ]; exact Complex.exp_int_mul _ k
  have hζk : ∀ k : ℤ, cexp ((k : ℂ) * (2 * π * I * α)) = ζ ^ k := fun k ↦ by
    rw [hζ]; exact Complex.exp_int_mul _ k
  clear_value Q ζ
  -- `ϑ(σ; 3σ) ≠ 0`
  have h3 : 0 < (3 * σ).im := by simp; linarith
  have hθ : jacobiTheta σ (3 * σ) ≠ 0 := by
    intro h
    obtain ⟨n, m, hnm⟩ := (LerchSums.jacobiTheta_eq_zero_iff σ (3 * σ) h3).1 h
    have him := congrArg Complex.im hnm
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, re_ofNat, im_ofNat,
      mul_re] at him
    have : (1 - 3 * (n : ℝ)) * σ.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · have : (3 : ℝ) * n = 1 := by linarith
      have : (3 : ℤ) * n = 1 := by exact_mod_cast this
      omega
    · linarith
  -- `T₀` by row 3.2.15
  have hT0 : ∑' n : ℤ, cubeSplitTerm ζ Q 0 n =
      qPochhammerInf (Q ^ 3) (Q ^ 3) ^ 2 /
        (qPochhammerInf (ζ ^ 3) (Q ^ 3) * qPochhammerInf (Q ^ 3 / ζ ^ 3) (Q ^ 3)) := by
    have hR0 : 0 < ‖Q ^ 3‖ := by rw [norm_pow]; positivity
    have hR1 : ‖Q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by norm_num)
    rw [← (appell_partialFraction hR0 hR1 (pow_ne_zero 3 hζ0) hw).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [cubeSplitTerm, Nat.cast_zero, zero_mul, zpow_zero, mul_one]
    rw [tri3_eq, ← zpow_natCast Q 3, ← zpow_mul, ← zpow_mul]
    norm_num
  -- `T₁ = e^{3πiα} ... `: `μ(3α, σ; 3σ) = e^{3πiα}/ϑ · T₁`
  have hT1 : lerchMu (3 * α) σ (3 * σ) =
      cexp (π * I * (3 * α)) / jacobiTheta σ (3 * σ) * ∑' n : ℤ, cubeSplitTerm ζ Q 1 n := by
    rw [lerchMu, LerchSums.lerchSeries]
    refine congrArg (HMul.hMul _) (tsum_congr fun n ↦ ?_)
    have e1 : π * I * ((n : ℂ) ^ 2 + n) * (3 * σ) + 2 * π * I * n * σ =
        ((3 * n * (n + 1) / 2 : ℤ) : ℂ) * (2 * π * I * σ) + ((1 : ℕ) * n : ℤ) * (2 * π * I * σ) := by
      rw [tri3_cast]; push_cast; ring
    have e2 : 2 * π * I * n * (3 * σ) + 2 * π * I * (3 * α) =
        ((3 : ℤ) : ℂ) * (2 * π * I * α) + ((3 * n : ℤ) : ℂ) * (2 * π * I * σ) := by
      push_cast; ring
    rw [LerchSums.lerchTerm, cubeSplitTerm, e1, e2, Complex.exp_add, Complex.exp_add]
    simp only [hQk, hζk, zpow_ofNat]
    ring
  -- `T₂`: reindex `n ↦ -n-1`
  have hT2 : lerchMu (3 * σ - 3 * α) σ (3 * σ) =
      cexp (π * I * (3 * σ - 3 * α)) / jacobiTheta σ (3 * σ) *
        (ζ ^ 3 * Q⁻¹ * ∑' n : ℤ, cubeSplitTerm ζ Q 2 n) := by
    rw [lerchMu, LerchSums.lerchSeries]
    refine congrArg (HMul.hMul _) ?_
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight 1)
    rw [← e.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have he : e m = -m - 1 := rfl
    rw [he]
    have e1 : π * I * ((((-m - 1 : ℤ)) : ℂ) ^ 2 + ((-m - 1 : ℤ) : ℂ)) * (3 * σ) +
        2 * π * I * ((-m - 1 : ℤ) : ℂ) * σ =
        ((3 * m * (m + 1) / 2 : ℤ) : ℂ) * (2 * π * I * σ) + ((-m - 1 : ℤ) : ℂ) * (2 * π * I * σ) := by
      rw [tri3_cast]; push_cast; ring
    have e2 : 2 * π * I * ((-m - 1 : ℤ) : ℂ) * (3 * σ) + 2 * π * I * (3 * σ - 3 * α) =
        ((-3 : ℤ) : ℂ) * (2 * π * I * α) + ((-(3 * m) : ℤ) : ℂ) * (2 * π * I * σ) := by
      push_cast; ring
    rw [LerchSums.lerchTerm, cubeSplitTerm, e1, e2, Complex.exp_add, Complex.exp_add, hQk, hQk, hζk]
    have hy : Q ^ m ≠ 0 := zpow_ne_zero _ hQ0
    have hden : 1 - ζ ^ 3 * Q ^ (3 * m) ≠ 0 := by
      intro h
      apply hw (-m)
      rw [zpow_neg, ← zpow_natCast Q 3, ← zpow_mul, show ((3 : ℕ) : ℤ) * m = 3 * m by norm_cast]
      exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
    rw [hQk]
    have a1 : Q ^ (-m - 1) = (Q ^ m)⁻¹ * Q⁻¹ := by
      rw [zpow_sub₀ hQ0, zpow_neg, zpow_one, div_eq_mul_inv]
    have a2 : Q ^ (-(3 * m)) = ((Q ^ m) ^ 3)⁻¹ := by
      rw [zpow_neg, mul_comm, zpow_mul]; norm_cast
    have a3 : Q ^ (((2 : ℕ) : ℤ) * m) = (Q ^ m) ^ 2 := by
      rw [mul_comm, zpow_mul]; norm_cast
    have a4 : Q ^ (3 * m) = (Q ^ m) ^ 3 := by
      rw [mul_comm, zpow_mul]; norm_cast
    have a5 : ζ ^ (-3 : ℤ) = (ζ ^ 3)⁻¹ := by rw [zpow_neg]; norm_cast
    have a6 : (-1 : ℂ) ^ (-m - 1) = -(-1) ^ m := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_neg, ← inv_zpow, inv_neg, inv_one]; ring
    rw [a1, a2, a3, a4, a5, a6]
    rw [a4] at hden
    generalize Q ^ m = y at *
    generalize Q ^ (3 * m * (m + 1) / 2) = E
    generalize (-1 : ℂ) ^ m = s
    have hden' : -1 + y ^ 3 * ζ ^ 3 ≠ 0 := fun h ↦ hden (by linear_combination -h)
    have hden'' : 1 - y ^ 3 * ζ ^ 3 ≠ 0 := fun h ↦ hden (by linear_combination h)
    field_simp
    linear_combination (s * E) * mul_inv_cancel₀ hden'
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    hT0, hT1, hT2]
  have k1 : cexp (-3 * π * I * α) * cexp (π * I * (3 * α)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have k2 : cexp (-3 * π * I * α) * cexp (-π * I * σ) * cexp (π * I * (3 * σ - 3 * α)) * ζ ^ 3 =
      Q := by
    rw [hζ, hQ, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [pow_zero, pow_one, one_mul, zero_add]
  generalize ∑' (n : ℤ), cubeSplitTerm ζ Q 1 n = S1
  generalize ∑' (n : ℤ), cubeSplitTerm ζ Q 2 n = S2
  have key : cexp (-3 * π * I * α) * jacobiTheta σ (3 * σ) *
      (ζ * (cexp (π * I * (3 * α)) / jacobiTheta σ (3 * σ) * S1) +
        ζ ^ 2 * cexp (-π * I * σ) * (cexp (π * I * (3 * σ - 3 * α)) / jacobiTheta σ (3 * σ) *
          (ζ ^ 3 * Q⁻¹ * S2))) =
      ζ * S1 * (cexp (-3 * π * I * α) * cexp (π * I * (3 * α))) +
        ζ ^ 2 * S2 * (cexp (-3 * π * I * α) * cexp (-π * I * σ) *
          cexp (π * I * (3 * σ - 3 * α)) * ζ ^ 3) * Q⁻¹ := by
    field_simp
  rw [key, k1, k2, mul_assoc _ Q, mul_inv_cancel₀ hQ0]
  ring

/-! ### Row 3.2.18: Lattice shift of `μ` in its first argument (`p2:lem:mushift`) -/

/-- The elliptic factor `ε_m(u, v; τ) = (-1)^m e^{2πim(u-v) + πim²τ}` (`p2:lem:mushift`). -/
noncomputable def lerchShiftEps (m : ℕ) (u v τ : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * cexp (2 * π * I * m * (u - v) + π * I * (m : ℂ) ^ 2 * τ)

/-- The finite exponential sum `Θ_m(u, v; τ)` of `p2:lem:mushift`: `Θ_0 = 0`,
`Θ_{m+1} = -e^{2πi(u+mτ-v)+πiτ} Θ_m - i e^{πi(u+mτ-v)+3πiτ/4}`. -/
noncomputable def lerchShiftTheta : ℕ → ℂ → ℂ → ℂ → ℂ
  | 0, _, _, _ => 0
  | m + 1, u, v, τ =>
      -cexp (2 * π * I * (u + m * τ - v) + π * I * τ) * lerchShiftTheta m u v τ -
        I * cexp (π * I * (u + m * τ - v) + 3 * π * I * τ / 4)

private lemma not_mem_lattice_add' {u τ : ℂ} (hu : u ∉ lattice τ) (k l : ℤ) :
    u + k * τ + l ∉ lattice τ := by
  rintro ⟨n, m, h⟩; exact hu ⟨n - k, m - l, by push_cast; linear_combination h⟩

private lemma mu_tau_step {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMu (u + τ) v τ =
      -I * cexp (π * I * (u - v) + 3 * π * I * τ / 4) -
        cexp (2 * π * I * (u - v) + π * I * τ) * lerchMu u v τ := by
  have h := LerchSums.lerchMu_add_tau_left hτ hu hv
  have hE : cexp (2 * π * I * (u - v) + π * I * τ) * cexp (-2 * π * I * (u - v) - π * I * τ) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hF : cexp (2 * π * I * (u - v) + π * I * τ) * cexp (-π * I * (u - v) - π * I * τ / 4) =
      cexp (π * I * (u - v) + 3 * π * I * τ / 4) := by
    rw [← Complex.exp_add]; congr 1; ring
  have := congrArg (fun x ↦ cexp (2 * π * I * (u - v) + π * I * τ) * x) h
  simp only [mul_add] at this
  rw [← mul_assoc, hE, one_mul] at this
  rw [← hF]
  linear_combination this

private lemma mu_nat_shift {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) :
    ∀ (k : ℕ) {x : ℂ}, x ∉ lattice τ → lerchMu (x + k) v τ = (-1 : ℂ) ^ k * lerchMu x v τ := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hk : x + (k : ℂ) ∉ lattice τ := by simpa using not_mem_lattice_add' hx 0 k
    rw [show x + ((k + 1 : ℕ) : ℂ) = (x + k) + 1 by push_cast; ring,
      LerchSums.lerchMu_add_one_left hτ hk hv, ih hx, pow_succ]; ring

private lemma mu_int_shift {x v τ : ℂ} (hτ : 0 < τ.im) (hx : x ∉ lattice τ) (hv : v ∉ lattice τ)
    (n : ℤ) : lerchMu (x + n) v τ = (-1 : ℂ) ^ n * lerchMu x v τ := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using mu_nat_shift hτ hv k hx
  · have hk : x + ((-(k : ℤ) : ℤ) : ℂ) ∉ lattice τ := by simpa using not_mem_lattice_add' hx 0 (-k)
    have h := mu_nat_shift hτ hv k hk
    rw [show x + ((-(k : ℤ) : ℤ) : ℂ) + (k : ℂ) = x by push_cast; ring] at h
    rw [zpow_neg, zpow_natCast, h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)),
      one_mul]

/-- **Lemma 3.2.18** (`p2:lem:mushift`). For `τ ∈ ℍ`, `u, v ∉ ℤτ + ℤ`, `m ∈ ℤ_{≥0}`, `n ∈ ℤ`:
`μ(u + mτ + n, v; τ) = (-1)^n [ε_m(u, v; τ) μ(u, v; τ) + Θ_m(u, v; τ)]`; in particular
`μ(u + τ, v; τ) = -i e^{πi(u-v) + 3πiτ/4} - e^{2πi(u-v) + πiτ} μ(u, v; τ)`. -/
theorem lerchMu_shift {τ u v : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    (∀ (m : ℕ) (n : ℤ), lerchMu (u + m * τ + n) v τ =
      (-1 : ℂ) ^ n * (lerchShiftEps m u v τ * lerchMu u v τ + lerchShiftTheta m u v τ)) ∧
    lerchMu (u + τ) v τ =
      -I * cexp (π * I * (u - v) + 3 * π * I * τ / 4) -
        cexp (2 * π * I * (u - v) + π * I * τ) * lerchMu u v τ := by
  refine ⟨fun m n ↦ ?_, mu_tau_step hτ hu hv⟩
  have hm : ∀ m : ℕ, lerchMu (u + m * τ) v τ =
      lerchShiftEps m u v τ * lerchMu u v τ + lerchShiftTheta m u v τ := by
    intro m
    induction m with
    | zero => simp [lerchShiftEps, lerchShiftTheta]
    | succ m ih =>
      have hmτ : u + (m : ℂ) * τ ∉ lattice τ := by simpa using not_mem_lattice_add' hu m 0
      rw [show u + ((m + 1 : ℕ) : ℂ) * τ = (u + m * τ) + τ by push_cast; ring,
        mu_tau_step hτ hmτ hv, ih]
      simp only [lerchShiftEps, lerchShiftTheta]
      have e : (-1 : ℂ) ^ (m + 1) * cexp (2 * π * I * ((m + 1 : ℕ) : ℂ) * (u - v) +
            π * I * ((m + 1 : ℕ) : ℂ) ^ 2 * τ) =
          -cexp (2 * π * I * (u + m * τ - v) + π * I * τ) *
            ((-1 : ℂ) ^ m * cexp (2 * π * I * (m : ℂ) * (u - v) + π * I * (m : ℂ) ^ 2 * τ)) := by
        have : 2 * π * I * ((m + 1 : ℕ) : ℂ) * (u - v) + π * I * ((m + 1 : ℕ) : ℂ) ^ 2 * τ =
            2 * π * I * (u + m * τ - v) + π * I * τ +
              (2 * π * I * (m : ℂ) * (u - v) + π * I * (m : ℂ) ^ 2 * τ) := by push_cast; ring
        rw [pow_succ, this, Complex.exp_add]; ring
      rw [e]
      ring
  have hmτ : u + (m : ℂ) * τ ∉ lattice τ := by simpa using not_mem_lattice_add' hu m 0
  rw [mu_int_shift hτ hmτ hv, hm]

/-! ### Row 3.2.19: Collapse to a single `μ` (`p2:cor:collapse`) -/

/-- **Corollary 3.2.19** (`p2:cor:collapse`). In the setting of Theorem 3.2.17 (`w ∉ R^ℤ`),
suppose `3σ - 6α = m(3σ) + n` with `m ∈ ℤ_{≥0}`, `n ∈ ℤ`. Then
`ζ μ(3α, σ; 3σ) + ζ² e^{-πiσ} μ(3σ - 3α, σ; 3σ) = c μ(3α, σ; 3σ) + d` with
`c = ζ + ζ² e^{-πiσ} (-1)^n ε_m`, `d = ζ² e^{-πiσ} (-1)^n Θ_m` at `(u, v, τ) = (3α, σ, 3σ)`.
Special cases: for `m = 0`, `d = 0` and `c = ζ + (-1)^n ζ² e^{-πiσ}`; for `m = 1` and `n` odd,
`c = ζ + ζ⁵` and `d = i ζ² e^{3πiα} e^{πiσ/4}`. -/
theorem g3_collapse_to_mu {σ α : ℂ} (hσ : 0 < σ.im)
    (hw : ∀ n : ℤ, cexp (2 * π * I * α) ^ 3 ≠ (cexp (2 * π * I * σ) ^ 3) ^ n)
    {m : ℕ} {n : ℤ} (hmn : 3 * σ - 6 * α = m * (3 * σ) + n) :
    (cexp (2 * π * I * α) * lerchMu (3 * α) σ (3 * σ) +
        cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * lerchMu (3 * σ - 3 * α) σ (3 * σ) =
      (cexp (2 * π * I * α) + cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * (-1 : ℂ) ^ n *
          lerchShiftEps m (3 * α) σ (3 * σ)) * lerchMu (3 * α) σ (3 * σ) +
        cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * (-1 : ℂ) ^ n *
          lerchShiftTheta m (3 * α) σ (3 * σ)) ∧
    (m = 0 →
      cexp (2 * π * I * α) * lerchMu (3 * α) σ (3 * σ) +
          cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * lerchMu (3 * σ - 3 * α) σ (3 * σ) =
        (cexp (2 * π * I * α) + (-1 : ℂ) ^ n * cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ)) *
          lerchMu (3 * α) σ (3 * σ)) ∧
    (m = 1 → Odd n →
      cexp (2 * π * I * α) * lerchMu (3 * α) σ (3 * σ) +
          cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * lerchMu (3 * σ - 3 * α) σ (3 * σ) =
        (cexp (2 * π * I * α) + cexp (2 * π * I * α) ^ 5) * lerchMu (3 * α) σ (3 * σ) +
          I * cexp (2 * π * I * α) ^ 2 * cexp (3 * π * I * α) * cexp (π * I * σ / 4)) := by
  have h3 : 0 < (3 * σ).im := by simp; linarith
  -- `3α ∉ Λ(3σ)` and `σ ∉ Λ(3σ)`
  have hu : 3 * α ∉ lattice (3 * σ) := by
    rintro ⟨k, l, hkl⟩
    apply hw k
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul,
      show ((3 : ℕ) : ℂ) * (2 * π * I * α) = 2 * π * I * (3 * α) by push_cast; ring, hkl,
      show 2 * π * I * ((k : ℂ) * (3 * σ) + l) = (k : ℂ) * ((3 : ℕ) * (2 * π * I * σ)) +
        l * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  have hv : σ ∉ lattice (3 * σ) := by
    rintro ⟨k, l, hkl⟩
    have him := congrArg Complex.im hkl
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, re_ofNat, im_ofNat,
      mul_re] at him
    have : (1 - 3 * (k : ℝ)) * σ.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · have : (3 : ℝ) * k = 1 := by linarith
      have : (3 : ℤ) * k = 1 := by exact_mod_cast this
      omega
    · linarith
  have hshift : lerchMu (3 * σ - 3 * α) σ (3 * σ) =
      (-1 : ℂ) ^ n * (lerchShiftEps m (3 * α) σ (3 * σ) * lerchMu (3 * α) σ (3 * σ) +
        lerchShiftTheta m (3 * α) σ (3 * σ)) := by
    rw [show 3 * σ - 3 * α = 3 * α + m * (3 * σ) + n by linear_combination hmn]
    exact (lerchMu_shift h3 hu hv).1 m n
  have ha : cexp (2 * π * I * α) * lerchMu (3 * α) σ (3 * σ) +
        cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * lerchMu (3 * σ - 3 * α) σ (3 * σ) =
      (cexp (2 * π * I * α) + cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * (-1 : ℂ) ^ n *
          lerchShiftEps m (3 * α) σ (3 * σ)) * lerchMu (3 * α) σ (3 * σ) +
        cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * (-1 : ℂ) ^ n *
          lerchShiftTheta m (3 * α) σ (3 * σ) := by
    rw [hshift]; ring
  refine ⟨ha, fun hm0 ↦ ?_, fun hm1 hn ↦ ?_⟩
  · subst hm0
    rw [ha]
    norm_num [lerchShiftEps, lerchShiftTheta]
    exact Or.inl (by ring)
  · subst hm1
    rw [ha, hn.neg_one_zpow]
    simp only [lerchShiftEps, lerchShiftTheta, pow_one, Nat.cast_zero, zero_mul, add_zero,
      mul_zero, Nat.cast_one]
    have e1 : cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * -1 *
        (-1 * cexp (2 * π * I * (3 * α - σ) + π * I * (3 * σ))) = cexp (2 * π * I * α) ^ 5 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have : ∀ a b c : ℂ, a * b * -1 * (-1 * c) = a * b * c := by intros; ring
      rw [this, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp (2 * π * I * α) ^ 2 * cexp (-π * I * σ) * -1 *
        (-(-cexp (2 * π * I * (3 * α - σ) + π * I * (3 * σ)) * 0) -
          I * cexp (π * I * (3 * α - σ) + 3 * π * I * (3 * σ) / 4)) =
        I * cexp (2 * π * I * α) ^ 2 * cexp (3 * π * I * α) * cexp (π * I * σ / 4) := by
      rw [mul_zero, neg_zero, zero_sub]
      have : cexp (-π * I * σ) * cexp (π * I * (3 * α - σ) + 3 * π * I * (3 * σ) / 4) =
          cexp (3 * π * I * α) * cexp (π * I * σ / 4) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      linear_combination (I * cexp (2 * π * I * α) ^ 2) * this
    rw [add_mul, ← e1, ← e2]
    ring

end MockTheta.ThirdOrder
