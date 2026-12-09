import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.SeventhData
import MockTheta.BaileyChain.Bailey
import MockTheta.BaileyChain.Seventh

/-!
# Bailey machinery for the seventh order functions

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.2 Bailey machinery.

Euler's two expansions and the finite `q`-binomial theorem, Cauchy's Durfee-square identity at
`z = q^c`, and the limiting Bailey lemma for `a = q^j` (`j ≤ 2`) and a Bailey pair with an exponential
growth bound on `α`, all for `‖q‖ < 1`.

## Main declarations
* `MockTheta.SeventhOrder.euler_expansions` — Lemma `p4:lem:euler2`.
* `MockTheta.SeventhOrder.cauchy_durfee` — Lemma `p4:lem:cauchy`.
* `MockTheta.SeventhOrder.bailey_limit` — Theorem `p4:thm:bailey`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.2.2`, `5.2.4`, `5.2.6`.

Declarations of this section that live elsewhere and are imported, not redeclared:
* Row 5.2.1 (`p4:def:bailey`): `MockTheta.BaileyChain.BaileyPair` (`MockTheta.BaileyChain.Bailey`).
* Row 5.2.7 (`p4:def:T`): `MockTheta.SeventhOrder.Tpoly`, `Tpoly'` (`MockTheta.Kernel.SeventhData`).
* Row 5.2.8 (`p4:def:alpha`): `MockTheta.SeventhOrder.alpha0`, `alpha1`, `alpha2` (`MockTheta.Kernel.SeventhData`).
* Row 5.2.9 (`p4:prop:BP`): `MockTheta.SeventhOrder.baileyPair_F0`, `baileyPair_F1`, `baileyPair_F2`
  (`MockTheta.BaileyChain.Seventh`).
A formal-power-series version of the limiting Bailey lemma, without the growth bound, is in
`MockTheta.SeventhOrder.FormalBaileyLimitCorneredPaths` (over `ℤ[[q]]` only).
-/

namespace MockTheta.SeventhOrder

open MockTheta.BaileyChain (qPochhammer qPochhammerInf gaussBinom BaileyPair)

/-! ### Row 5.2.2: Euler's two expansions and the finite `q`-binomial theorem (`p4:lem:euler2`) -/

/-- **Lemma 5.2.2** (`p4:lem:euler2`). Euler's two expansions and the finite `q`-binomial theorem
on `‖q‖ < 1`. -/
theorem euler_expansions {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ z : ℂ,
      qPochhammerInf z q =
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k.choose 2) * z ^ k / qPochhammer q q k) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      1 / qPochhammerInf z q = ∑' k : ℕ, z ^ k / qPochhammer q q k) ∧
    (∀ (N : ℕ) (z : ℂ),
      qPochhammer z q N =
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k) := by
  refine ⟨fun z ↦ ?_, fun z hz ↦ (MockTheta.BaileyChain.euler_one hq hz).symm, fun N z ↦ ?_⟩
  · have h := (MockTheta.BaileyChain.euler_two hq (-z)).symm
    rw [neg_neg] at h
    rw [h]
    refine tsum_congr fun k ↦ ?_
    rw [neg_pow z k]; ring
  · induction N with
    | zero => simp
    | succ N ih =>
      rw [MockTheta.BaileyChain.qPochhammer_succ_right, ih, mul_sub, mul_one, Finset.sum_mul]
      have hqN : qPochhammer q q N ≠ 0 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq N
      have hqN1 : qPochhammer q q (N + 1) ≠ 0 :=
        MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (N + 1)
      have h0 : (-1 : ℂ) ^ 0 * q ^ ((0 : ℕ).choose 2) * gaussBinom (N + 1) 0 q * z ^ 0 =
          (-1 : ℂ) ^ 0 * q ^ ((0 : ℕ).choose 2) * gaussBinom N 0 q * z ^ 0 := by
        rw [MockTheta.BaileyChain.gaussBinom_zero (N + 1) hqN1, MockTheta.BaileyChain.gaussBinom_zero N hqN]
      have htop :
          (-1 : ℂ) ^ (N + 1) * q ^ ((N + 1).choose 2) * gaussBinom (N + 1) (N + 1) q *
              z ^ (N + 1) =
            -((-1 : ℂ) ^ N * q ^ (N.choose 2) * gaussBinom N N q * z ^ N * (z * q ^ N)) := by
        rw [MockTheta.BaileyChain.gaussBinom_self (N + 1) hqN1, MockTheta.BaileyChain.gaussBinom_self N hqN]
        have hch : (N + 1).choose 2 = N.choose 2 + N := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        rw [hch, pow_add, pow_succ (-1 : ℂ), pow_succ z]; ring
      have hmid :
          ∑ k ∈ Finset.range N,
              (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1).choose 2) * gaussBinom (N + 1) (k + 1) q *
                z ^ (k + 1) =
            (∑ k ∈ Finset.range N,
              (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1).choose 2) * gaussBinom N (k + 1) q *
                z ^ (k + 1)) -
            (∑ k ∈ Finset.range N,
              (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k * (z * q ^ N)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k < N := Finset.mem_range.mp hk
        rw [MockTheta.BaileyChain.gaussBinom_succ_right N k hqN1]
        have hch : (k + 1).choose 2 + (N - k) = k.choose 2 + N := by
          have : (k + 1).choose 2 = k.choose 2 + k := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          omega
        have hpow : q ^ ((k + 1).choose 2) * q ^ (N - k) = q ^ (k.choose 2) * q ^ N := by
          rw [← pow_add, ← pow_add, hch]
        rw [pow_succ (-1 : ℂ), pow_succ z]
        linear_combination
          -((-1 : ℂ) ^ k * gaussBinom N k q * z ^ k * z) * hpow
      have hL1 := Finset.sum_range_succ'
        (fun k ↦ (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k) N
      have hL2 := Finset.sum_range_succ
        (fun k ↦ (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k * (z * q ^ N)) N
      have hR1 := Finset.sum_range_succ'
        (fun k ↦ (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom (N + 1) k q * z ^ k) (N + 1)
      have hR2 := Finset.sum_range_succ
        (fun k ↦ (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1).choose 2) * gaussBinom (N + 1) (k + 1) q *
          z ^ (k + 1)) N
      rw [hL1, hL2, hR1, hR2]
      linear_combination -(h0 + htop + hmid)

/-! ### Row 5.2.4: Cauchy / Durfee square identity (`p4:lem:cauchy`) -/

/-- **Lemma 5.2.4** (`p4:lem:cauchy`). Cauchy's Durfee-square identity at `z = q^c` (`c : ℕ`)
for `‖q‖ < 1`:
`∑_{m ≥ 0} (q^c)^m q^{m^2} / ((q)_m (q^{c + 1}; q)_m) = 1 / (q^{c + 1}; q)_∞`.
(Following `p4:lem:cauchy`, the identity is stated at `z = q^c`, `c : ℕ`; the general complex-`z`
version is not claimed.) -/
theorem cauchy_durfee {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) :
    ∑' m : ℕ, (q ^ c) ^ m * q ^ (m ^ 2) /
        (qPochhammer q q m * qPochhammer (q ^ c * q) q m) =
      1 / qPochhammerInf (q ^ c * q) q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hinf : qPochhammerInf ((0 : ℂ) ^ c * 0) 0 = 1 := by simp [qPochhammerInf]
    rw [hinf, div_one]
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      have hsq : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
      rw [zero_pow hsq, mul_zero, zero_div]
  · have hqc1_ne : qPochhammerInf (q ^ c * q) q ≠ 0 := by
      apply MockTheta.BaileyChain.qPochhammerInf_ne_zero hq
      intro k hk
      have h1 : ‖q ^ c * q * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_succ, ← pow_add] at h1
      have hlt : ‖q‖ ^ (c + 1 + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith
    obtain ⟨M, hMpos, hM⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hq
    let f : ℕ → ℕ → ℂ := fun m k ↦
      (-1 : ℂ) ^ k * q ^ (m ^ 2 + c * m + k * (m + c + 1) + k.choose 2) /
        (qPochhammer q q m * qPochhammer q q k)
    have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
      have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ k) :=
        summable_geometric_of_lt_one (norm_nonneg q) hq
      have hprod : Summable (fun p : ℕ × ℕ ↦ (M * M) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)) :=
        (hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg (norm_nonneg q) _)
          (fun _ ↦ pow_nonneg (norm_nonneg q) _)).mul_left (M * M)
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod)
      simp only [f, div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      have hle : p.1 + p.2 ≤ p.1 ^ 2 + c * p.1 + p.2 * (p.1 + c + 1) + p.2.choose 2 := by
        have hm : p.1 ≤ p.1 ^ 2 := Nat.le_self_pow (by norm_num) p.1
        nlinarith
      have hqp : ‖q‖ ^ (p.1 ^ 2 + c * p.1 + p.2 * (p.1 + c + 1) + p.2.choose 2) ≤
          ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
        rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
      have hb : ‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖ ≤ M * M :=
        mul_le_mul (hM p.1) (hM p.2) (norm_nonneg _) hMpos.le
      calc
        ‖q‖ ^ (p.1 ^ 2 + c * p.1 + p.2 * (p.1 + c + 1) + p.2.choose 2) *
            (‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖)
          ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * (M * M) :=
              mul_le_mul hqp hb (by positivity) (by positivity)
        _ = (M * M) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
    have hmul_eq :
        qPochhammerInf (q ^ c * q) q *
            ∑' m : ℕ, (q ^ c) ^ m * q ^ (m ^ 2) /
              (qPochhammer q q m * qPochhammer (q ^ c * q) q m) =
          ∑' p : ℕ × ℕ, f p.1 p.2 := by
      rw [← tsum_mul_left, hsum_f.tsum_prod]
      refine tsum_congr fun m ↦ ?_
      have hsp := MockTheta.BaileyChain.qPochhammerInf_split (q ^ c * q) hq m
      have hne_m : qPochhammer (q ^ c * q) q m ≠ 0 := by
        intro h0; apply hqc1_ne; rw [hsp, h0, zero_mul]
      have hne_qm := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq m
      have hred : qPochhammerInf (q ^ c * q) q *
            ((q ^ c) ^ m * q ^ (m ^ 2) / (qPochhammer q q m * qPochhammer (q ^ c * q) q m)) =
          ((q ^ c) ^ m * q ^ (m ^ 2) / qPochhammer q q m) *
            qPochhammerInf (q ^ c * q * q ^ m) q := by
        rw [hsp]; field_simp [hne_m, hne_qm]
      rw [hred, (euler_expansions hq).1 (q ^ c * q * q ^ m), ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [f]
      have hpow : (q ^ c) ^ m * q ^ (m ^ 2) * (q ^ (k.choose 2) * (q ^ c * q * q ^ m) ^ k) =
          q ^ (m ^ 2 + c * m + k * (m + c + 1) + k.choose 2) := by
        have h1 : q ^ c * q * q ^ m = q ^ (m + c + 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [h1, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
      calc
        (q ^ c) ^ m * q ^ (m ^ 2) / qPochhammer q q m *
            ((-1 : ℂ) ^ k * q ^ (k.choose 2) * (q ^ c * q * q ^ m) ^ k / qPochhammer q q k)
          = (-1 : ℂ) ^ k * ((q ^ c) ^ m * q ^ (m ^ 2) *
              (q ^ (k.choose 2) * (q ^ c * q * q ^ m) ^ k)) /
              (qPochhammer q q m * qPochhammer q q k) := by ring
        _ = (-1 : ℂ) ^ k * q ^ (m ^ 2 + c * m + k * (m + c + 1) + k.choose 2) /
              (qPochhammer q q m * qPochhammer q q k) := by rw [hpow]
    let e : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ :=
      { toFun := fun s ↦ (s.1 - s.2.1, s.2.1)
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
        left_inv := fun ⟨N, ⟨k, hk⟩⟩ ↦ by
          dsimp only
          have h1 : N - k + k = N := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
          exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
        right_inv := fun ⟨m, k⟩ ↦ by simp }
    have hsum_sig : Summable (fun s : Σ N : ℕ, Fin (N + 1) ↦ f (s.1 - s.2.1) s.2.1) :=
      (e.summable_iff (f := fun p : ℕ × ℕ ↦ f p.1 p.2)).mpr hsum_f
    have hreidx : ∑' p : ℕ × ℕ, f p.1 p.2 =
        ∑' N : ℕ, ∑ k ∈ Finset.range (N + 1), f (N - k) k := by
      rw [← e.tsum_eq]
      change ∑' s : Σ N : ℕ, Fin (N + 1), f (s.1 - s.2.1) s.2.1 = _
      rw [hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
      refine tsum_congr fun N ↦ ?_
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ f (N - k) k)]
    have hinner : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1), f (N - k) k = if N = 0 then 1 else 0 := by
      intro N
      cases N with
      | zero => simp [f]
      | succ N' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        set N := N' + 1
        have hqN : qPochhammer q q N ≠ 0 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq N
        have hterm : ∀ k ∈ Finset.range (N + 1),
            f (N - k) k =
              (q ^ (N ^ 2 + c * N) / qPochhammer q q N) *
                ((-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q *
                  (q ^ (1 - (N : ℤ))) ^ k) := by
          intro k hk
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [f]
          rw [MockTheta.BaileyChain.gaussBinom_of_le hkN]
          have hpow : q ^ ((N - k) ^ 2 + c * (N - k) + k * (N - k + c + 1) + k.choose 2) =
              q ^ (N ^ 2 + c * N) * q ^ (k.choose 2) * (q ^ (1 - (N : ℤ))) ^ k := by
            rw [← zpow_natCast q, ← zpow_natCast q (N ^ 2 + c * N),
              ← zpow_natCast q (k.choose 2), ← zpow_natCast (q ^ (1 - (N : ℤ))) k, ← zpow_mul,
              ← zpow_add₀ hq0, ← zpow_add₀ hq0]
            refine congrArg (q ^ ·) ?_
            have hsub : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := Nat.cast_sub hkN
            push_cast [hsub]
            ring
          rw [hpow]
          have hne_k := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq k
          have hne_Nk := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (N - k)
          field_simp [hqN, hne_k, hne_Nk]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← (euler_expansions hq).2.2 N]
        have hzero : qPochhammer (q ^ (1 - (N : ℤ))) q N = 0 := by
          rw [MockTheta.BaileyChain.qPochhammer_eq_zero_iff]
          refine ⟨N', by omega, ?_⟩
          rw [← zpow_natCast q N', ← zpow_add₀ hq0]
          have hexp : 1 - (N : ℤ) + (N' : ℤ) = 0 := by push_cast [N]; ring
          rw [hexp, zpow_zero]
        rw [hzero, mul_zero]
    have hprod_one :
        qPochhammerInf (q ^ c * q) q *
            ∑' m : ℕ, (q ^ c) ^ m * q ^ (m ^ 2) /
              (qPochhammer q q m * qPochhammer (q ^ c * q) q m) = 1 := by
      rw [hmul_eq, hreidx, tsum_congr hinner, tsum_ite_eq]
    exact eq_one_div_of_mul_eq_one_right hprod_one

/-! ### Row 5.2.6: Limiting Bailey lemma (`p4:thm:bailey`) -/

/-- **Theorem 5.2.6** (`p4:thm:bailey`). For `‖q‖ < 1`, `a = q^j` (`j ≤ 2`), and a Bailey pair
`(α, β)` relative to `a` with exponential growth bound on `α`,
`∑_{n ≥ 0} a^n q^{n^2} β_n = (1 / (a q; q)_∞) ∑_{n ≥ 0} a^n q^{n^2} α_n`. -/
theorem bailey_limit {q : ℂ} (hq : ‖q‖ < 1) {j : ℕ} (hj : j ≤ 2)
    {α β : ℕ → ℂ} (hbp : BaileyPair (q ^ j) q α β)
    (hgrowth : ∃ C R : ℝ, ∀ n : ℕ, ‖α n‖ ≤ C * R ^ n) :
    ∑' n : ℕ, (q ^ j) ^ n * q ^ (n ^ 2) * β n =
      (1 / qPochhammerInf (q ^ j * q) q) *
        ∑' n : ℕ, (q ^ j) ^ n * q ^ (n ^ 2) * α n := by
  have _ := hj
  have hqj_inf_ne : qPochhammerInf (q ^ j * q) q ≠ 0 := by
    apply MockTheta.BaileyChain.qPochhammerInf_ne_zero hq
    intro k hk
    have h1 : ‖q ^ j * q * q ^ k‖ = 1 := by rw [hk, norm_one]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_succ, ← pow_add] at h1
    have hlt : ‖q‖ ^ (j + 1 + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  obtain ⟨M1, hM1pos, hM1⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hq
  obtain ⟨M2, hM2pos, hM2⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq (x := q ^ j * q)
    (fun k hk ↦ by
      have h1 : ‖q ^ j * q * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_succ, ← pow_add] at h1
      have hlt : ‖q‖ ^ (j + 1 + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith)
  obtain ⟨C₀, R₀, hα₀⟩ := hgrowth
  let C : ℝ := |C₀|
  let R : ℝ := max |R₀| 1
  have hC0 : 0 ≤ C := abs_nonneg C₀
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hα : ∀ n : ℕ, ‖α n‖ ≤ C * R ^ n := by
    intro n
    calc
      ‖α n‖ ≤ C₀ * R₀ ^ n := hα₀ n
      _ ≤ |C₀ * R₀ ^ n| := le_abs_self _
      _ = C * |R₀| ^ n := by rw [abs_mul, abs_pow]
      _ ≤ C * R ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n) hC0
  have hsum_gauss : Summable (fun r : ℕ ↦ ‖q‖ ^ (r ^ 2) * R ^ r) := by
    have ht : Filter.Tendsto (fun r : ℕ ↦ ‖q‖ ^ r) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
    have hlt_pos : (0 : ℝ) < 1 / (2 * R) := by positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ht) (1 / (2 * R)) hlt_pos
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective K))
    have hqK : ‖q‖ ^ (m + K) ≤ 1 / (2 * R) := by
      have h1 := hK (m + K) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) _)] at h1
      exact h1.le
    have hmul : ‖q‖ ^ (m + K) * R ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hqK hR0.le
      have h2 : 1 / (2 * R) * R = 1 / 2 := by field_simp [hR0.ne']
      linarith
    have hsq : ‖q‖ ^ ((m + K) ^ 2) * R ^ (m + K) = (‖q‖ ^ (m + K) * R) ^ (m + K) := by
      rw [mul_pow, ← pow_mul, sq]
    rw [hsq]
    exact pow_le_pow_left₀ (by positivity) hmul (m + K)
  let f : ℕ → ℕ → ℂ := fun r m ↦
    (q ^ j) ^ (r + m) * q ^ ((r + m) ^ 2) * α r /
      (qPochhammer q q m * qPochhammer (q ^ j * q) q (2 * r + m))
  have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
    have hgeom : Summable (fun m : ℕ ↦ ‖q‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (C * M1 * M2) * ((‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖q‖ ^ p.2)) :=
      (hsum_gauss.mul_of_nonneg hgeom (fun _ ↦ by positivity)
        (fun _ ↦ pow_nonneg (norm_nonneg q) _)).mul_left (C * M1 * M2)
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod)
    simp only [f, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have hqj_le : (‖q‖ ^ j) ^ (p.1 + p.2) ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) j) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hsq_le : ‖q‖ ^ ((p.1 + p.2) ^ 2) ≤ ‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2 := by
      rw [← pow_add]
      have hle : p.1 ^ 2 + p.2 ≤ (p.1 + p.2) ^ 2 := by
        have hm : p.2 ≤ p.2 ^ 2 := Nat.le_self_pow (by norm_num) p.2
        have hsq : (p.1 + p.2) ^ 2 = p.1 ^ 2 + 2 * p.1 * p.2 + p.2 ^ 2 := by ring
        omega
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
    have h1 : (‖q‖ ^ j) ^ (p.1 + p.2) * ‖q‖ ^ ((p.1 + p.2) ^ 2) ≤
        ‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2 := by
      calc
        (‖q‖ ^ j) ^ (p.1 + p.2) * ‖q‖ ^ ((p.1 + p.2) ^ 2)
          ≤ 1 * (‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2) :=
            mul_le_mul hqj_le hsq_le (pow_nonneg (norm_nonneg q) _) zero_le_one
        _ = ‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2 := one_mul _
    have h2 : ‖α p.1‖ ≤ C * R ^ p.1 := hα p.1
    have h3 : ‖(qPochhammer q q p.2)⁻¹‖ * ‖(qPochhammer (q ^ j * q) q (2 * p.1 + p.2))⁻¹‖ ≤
        M1 * M2 :=
      mul_le_mul (hM1 p.2) (hM2 (2 * p.1 + p.2)) (norm_nonneg _) hM1pos.le
    have hb12 : ((‖q‖ ^ j) ^ (p.1 + p.2) * ‖q‖ ^ ((p.1 + p.2) ^ 2)) * ‖α p.1‖ ≤
        (‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2) * (C * R ^ p.1) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc
      (‖q‖ ^ j) ^ (p.1 + p.2) * ‖q‖ ^ ((p.1 + p.2) ^ 2) * ‖α p.1‖ *
          (‖(qPochhammer q q p.2)⁻¹‖ * ‖(qPochhammer (q ^ j * q) q (2 * p.1 + p.2))⁻¹‖)
        ≤ ((‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2) * (C * R ^ p.1)) * (M1 * M2) :=
            mul_le_mul hb12 h3 (by positivity) (by positivity)
      _ = (C * M1 * M2) * ((‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖q‖ ^ p.2) := by ring
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦ by
        dsimp only
        have h1 : r + (n - r) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hr)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun ⟨r, m⟩ ↦ by simp }
  have hsum_sig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f s.2.1 (s.1 - s.2.1)) :=
    (e.summable_iff (f := fun p : ℕ × ℕ ↦ f p.1 p.2)).mpr hsum_f
  have hLHS : ∑' p : ℕ × ℕ, f p.1 p.2 = ∑' n : ℕ, (q ^ j) ^ n * q ^ (n ^ 2) * β n := by
    rw [← e.tsum_eq]
    change ∑' s : Σ n : ℕ, Fin (n + 1), f s.2.1 (s.1 - s.2.1) = _
    rw [hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r ↦ f r (n - r)), hbp n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [f]
    have h1 : r + (n - r) = n := Nat.add_sub_cancel' hrn
    have h2 : 2 * r + (n - r) = n + r := by omega
    rw [h1, h2]; ring
  have hRHS : ∑' p : ℕ × ℕ, f p.1 p.2 =
      (1 / qPochhammerInf (q ^ j * q) q) * ∑' r : ℕ, (q ^ j) ^ r * q ^ (r ^ 2) * α r := by
    rw [hsum_f.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hterm : ∀ m : ℕ,
        f r m = ((q ^ j) ^ r * q ^ (r ^ 2) * α r / qPochhammer (q ^ j * q) q (2 * r)) *
          ((q ^ (j + 2 * r)) ^ m * q ^ (m ^ 2) /
            (qPochhammer q q m * qPochhammer (q ^ (j + 2 * r) * q) q m)) := by
      intro m
      simp only [f]
      have hsp := MockTheta.BaileyChain.qPochhammer_add (q ^ j * q) q (2 * r) m
      have harg : q ^ j * q * q ^ (2 * r) = q ^ (j + 2 * r) * q := by
        rw [mul_right_comm, ← pow_add]
      rw [harg] at hsp
      have hpow : (q ^ j) ^ (r + m) * q ^ ((r + m) ^ 2) =
          ((q ^ j) ^ r * q ^ (r ^ 2)) * ((q ^ (j + 2 * r)) ^ m * q ^ (m ^ 2)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
      rw [hsp, hpow]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, cauchy_durfee hq (j + 2 * r)]
    have hsp := MockTheta.BaileyChain.qPochhammerInf_split (q ^ j * q) hq (2 * r)
    have harg : q ^ j * q * q ^ (2 * r) = q ^ (j + 2 * r) * q := by
      rw [mul_right_comm, ← pow_add]
    rw [harg] at hsp
    rw [hsp, div_mul_div_comm, mul_one, one_div, inv_mul_eq_div]
  rw [← hLHS, hRHS]

end MockTheta.SeventhOrder
