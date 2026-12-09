import Mathlib
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Rab
import MockTheta.SeventhOrder.Defs
import MockTheta.SeventhOrder.Indef
import MockTheta.SeventhOrder.BetaReduce

/-!
# The explicit evaluations

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.6 The explicit evaluations.

Lattice data for `c₁`, the inner unary theta functions `Θ_j` and `Ψ` with `Ψ(±1/6; τ) = η(τ)`, the three
explicit `β`-sums `Σ^{(1)}_{k, j}`, the coordinate-swap symmetry `σ`, and the completion identities
expressing `ϑ[1, 1]`, `ϑ[3, 5]`, `ϑ[5, 3]` in terms of `ℱ₀, ℱ₂, ℱ₁` and `R_{a, b}(21τ)`.

## Main declarations
* `MockTheta.SeventhOrder.P0_c1` — Lemma `p4:lem:lattice`.
* `MockTheta.SeventhOrder.innerTheta`, `MockTheta.SeventhOrder.innerPsi`, `MockTheta.SeventhOrder.innerTheta_props` —
  Lemma `p4:lem:inner`.
* `MockTheta.SeventhOrder.betaSumSigma`, `MockTheta.SeventhOrder.betaSum_c1` — Proposition `p4:prop:beta1`.
* `MockTheta.SeventhOrder.sigma_swap` — Lemma `p4:lem:swap`.
* `MockTheta.SeventhOrder.vth7_completion` — Theorem `p4:thm:completion`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.6.1`, `5.6.2`, `5.6.3`,
`5.6.4`, `5.6.5`.
-/

namespace MockTheta.SeventhOrder

open Complex Real Matrix
open MockTheta.LerchSums (betaFn Rab)

/-! ### Row 5.6.1: The lattice data for `c₁` (`p4:lem:lattice`) -/

private theorem B7_c1_left (μ : Fin 2 → ℝ) : B7 c1 μ = 7 * μ 0 := by
  unfold B7 IndefiniteTheta.bilinForm A7 c1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem B7_eval (x y : Fin 2 → ℝ) :
    B7 x y = 3 * x 0 * y 0 + 4 * x 0 * y 1 + 4 * x 1 * y 0 + 3 * x 1 * y 1 := by
  unfold B7 IndefiniteTheta.bilinForm A7
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem Q7_eval (ν : Fin 2 → ℝ) :
    Q7 ν = (3 / 2 : ℝ) * ν 0 ^ 2 + 4 * ν 0 * ν 1 + (3 / 2 : ℝ) * ν 1 ^ 2 := by
  unfold Q7 IndefiniteTheta.quadForm A7
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

open Classical in
/-- **Lemma 5.6.1** (`p4:lem:lattice`). Lattice data for `c = c₁ = (-3, 4)ᵀ`, `a = a_k`,
`b = a_j` with `k` odd, `1 ≤ k ≤ 5`: orthogonal lattice `⟨c₁⟩^⊥_ℤ = {(0, n)ᵀ}`, strip
representatives `P₀ = {λ e : λ ∈ {k/14 - 1, k/14 - 2, k/14 - 3}}` (including the representative
property needed by `betaSum_reduce`), second index `-j/2`, and orthogonal projections
`μ₀^⊥ = (0, 7λ/3)ᵀ`, `b^⊥ = (0, j/6)ᵀ`. -/
theorem P0_c1 {k j : ℤ} (hkOdd : Odd k) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    let P₀ : Finset (Fin 2 → ℝ) :=
      ({1, 2, 3} : Finset ℤ).image (fun m : ℤ ↦ (((k : ℝ) / 14 - (m : ℝ)) • e7))
    (∀ ξ : Fin 2 → ℤ, B7 c1 (fun i ↦ (ξ i : ℝ)) = 0 ↔ ξ 0 = 0) ∧
    (∀ μ : Fin 2 → ℝ, B7 c1 μ / (2 * Q7 c1) = -(μ 0) / 3) ∧
    (∀ μ₀ ∈ P₀,
      (∃ n : Fin 2 → ℤ, μ₀ = aVec k + fun i ↦ (n i : ℝ)) ∧
      0 ≤ B7 c1 μ₀ / (2 * Q7 c1) ∧ B7 c1 μ₀ / (2 * Q7 c1) < 1) ∧
    (∀ n : Fin 2 → ℤ,
      let μ : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
      0 ≤ B7 c1 μ / (2 * Q7 c1) → B7 c1 μ / (2 * Q7 c1) < 1 →
      ∃! p : {μ₀ // μ₀ ∈ P₀} × {ξ : Fin 2 → ℤ // B7 c1 (fun i ↦ (ξ i : ℝ)) = 0},
        μ = p.1.1 + fun i ↦ (p.2.1 i : ℝ)) ∧
    (∀ m : ℤ, m ∈ ({1, 2, 3} : Finset ℤ) →
      let lam : ℝ := (k : ℝ) / 14 - (m : ℝ)
      let μ₀ : Fin 2 → ℝ := lam • e7
      B7 c1 μ₀ / (2 * Q7 c1) = ((14 * (m : ℝ) - (k : ℝ)) / 42) ∧
      0 ≤ B7 c1 μ₀ / (2 * Q7 c1) ∧ B7 c1 μ₀ / (2 * Q7 c1) < 1 ∧
      μ₀ - (B7 c1 μ₀ / (2 * Q7 c1)) • c1 = ![0, 7 * lam / 3]) ∧
    B7 c1 (aVec j) = (j : ℝ) / 2 ∧
    aVec j - (B7 c1 (aVec j) / (2 * Q7 c1)) • c1 = ![0, (j : ℝ) / 6] ∧
    (∀ t : ℝ,
      Q7 ![0, t] = (3 / 2 : ℝ) * t ^ 2 ∧
      B7 ![0, t] ![0, (j : ℝ) / 6] = (j : ℝ) * t / 2) := by
  have _ := hkOdd
  intro P₀
  have hQc1 : Q7 c1 = -(21 / 2 : ℝ) := A7_facts.2.2.2.2.1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk5R : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have h1 : ∀ ξ : Fin 2 → ℤ, B7 c1 (fun i ↦ (ξ i : ℝ)) = 0 ↔ ξ 0 = 0 := by
    intro ξ
    rw [B7_c1_left]
    constructor
    · intro h
      have h0 : (ξ 0 : ℝ) = 0 := by linarith
      exact_mod_cast h0
    · intro h; simp [h]
  have h2 : ∀ μ : Fin 2 → ℝ, B7 c1 μ / (2 * Q7 c1) = -(μ 0) / 3 := by
    intro μ
    rw [B7_c1_left, hQc1]; ring
  have h5 : ∀ m : ℤ, m ∈ ({1, 2, 3} : Finset ℤ) →
      let lam : ℝ := (k : ℝ) / 14 - (m : ℝ)
      let μ₀ : Fin 2 → ℝ := lam • e7
      B7 c1 μ₀ / (2 * Q7 c1) = ((14 * (m : ℝ) - (k : ℝ)) / 42) ∧
      0 ≤ B7 c1 μ₀ / (2 * Q7 c1) ∧ B7 c1 μ₀ / (2 * Q7 c1) < 1 ∧
      μ₀ - (B7 c1 μ₀ / (2 * Q7 c1)) • c1 = ![0, 7 * lam / 3] := by
    intro m hm lam μ₀
    have hm_bounds : (1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> norm_num
    have hq_eq : B7 c1 μ₀ / (2 * Q7 c1) = (14 * (m : ℝ) - (k : ℝ)) / 42 := by
      rw [h2]
      simp only [μ₀, lam, e7, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
      ring
    refine ⟨hq_eq, by rw [hq_eq]; linarith, by rw [hq_eq]; linarith, ?_⟩
    rw [hq_eq]
    ext i; fin_cases i
    · simp only [μ₀, lam, e7, c1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change lam * 1 - (14 * (m : ℝ) - (k : ℝ)) / 42 * (-3) = 0
      simp only [lam]; ring
    · simp only [μ₀, lam, e7, c1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change lam * 1 - (14 * (m : ℝ) - (k : ℝ)) / 42 * 4 = 7 * lam / 3
      simp only [lam]; ring
  refine ⟨h1, h2, ?_, ?_, h5, ?_, ?_, ?_⟩
  · intro μ₀ hμ₀
    rcases Finset.mem_image.mp hμ₀ with ⟨m, hm, rfl⟩
    obtain ⟨_, hge, hlt, _⟩ := h5 m hm
    refine ⟨⟨![-m, -m], ?_⟩, hge, hlt⟩
    ext i; fin_cases i <;> (simp [aVec, e7]; ring)
  · intro n μ hge hlt
    rw [h2] at hge hlt
    have hμ0 : μ 0 = (k : ℝ) / 14 + (n 0 : ℝ) := by
      simp only [μ, aVec, e7, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        mul_one]
    rw [hμ0] at hge hlt
    have hn0_le : n 0 ≤ -1 := by
      have : (n 0 : ℝ) < 0 := by linarith
      have : (n 0 : ℤ) < 0 := by exact_mod_cast this
      omega
    have hn0_ge : -3 ≤ n 0 := by
      have : (-4 : ℝ) < (n 0 : ℝ) := by linarith
      have : (-4 : ℤ) < n 0 := by exact_mod_cast this
      omega
    let m : ℤ := -n 0
    have hm_mem : m ∈ ({1, 2, 3} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, m]; omega
    let μ₀ : Fin 2 → ℝ := ((k : ℝ) / 14 - (m : ℝ)) • e7
    have hμ₀_mem : μ₀ ∈ P₀ := Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩
    let ξ : Fin 2 → ℤ := ![0, n 1 + m]
    have hξ_perp : B7 c1 (fun i ↦ (ξ i : ℝ)) = 0 := (h1 ξ).mpr rfl
    refine ⟨(⟨μ₀, hμ₀_mem⟩, ⟨ξ, hξ_perp⟩), ?_, ?_⟩
    · ext i; fin_cases i
      · change (k : ℝ) / 14 * 1 + (n 0 : ℝ) = ((k : ℝ) / 14 - (m : ℝ)) * 1 + ((0 : ℤ) : ℝ)
        simp [m]
      · change (k : ℝ) / 14 * 1 + (n 1 : ℝ) = ((k : ℝ) / 14 - (m : ℝ)) * 1 + ((n 1 + m : ℤ) : ℝ)
        push_cast [m]; ring
    · rintro ⟨⟨μ₀', hμ₀'⟩, ⟨ξ', hξ'⟩⟩ hEq
      have hξ'0 : ξ' 0 = 0 := (h1 ξ').mp hξ'
      rcases Finset.mem_image.mp hμ₀' with ⟨m', hm', rfl⟩
      have heq0 := congrFun hEq 0
      simp only [μ, aVec, e7, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        mul_one, hξ'0, Int.cast_zero, add_zero] at heq0
      have hm'_R : (m' : ℝ) = (m : ℝ) := by simp only [m, Int.cast_neg]; linarith
      have hm'_eq : m' = m := by exact_mod_cast hm'_R
      have hμ_eq : ((k : ℝ) / 14 - (m' : ℝ)) • e7 = μ₀ := by simp only [μ₀, hm'_eq]
      have heq1 := congrFun hEq 1
      simp only [μ, aVec, e7, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, hm'_eq] at heq1
      have hξ'1_R : (ξ' 1 : ℝ) = ((n 1 + m : ℤ) : ℝ) := by push_cast; linarith
      have hξ'1 : ξ' 1 = n 1 + m := by exact_mod_cast hξ'1_R
      have hξ_eq : ξ' = ξ := by
        ext i; fin_cases i
        · exact hξ'0
        · exact hξ'1
      exact Prod.ext (Subtype.ext hμ_eq) (Subtype.ext hξ_eq)
  · rw [B7_c1_left]; simp [aVec, e7]; ring
  · rw [h2]
    ext i; fin_cases i
    · change (j : ℝ) / 14 * 1 - -((j : ℝ) / 14 * 1) / 3 * (-3) = 0; ring
    · change (j : ℝ) / 14 * 1 - -((j : ℝ) / 14 * 1) / 3 * 4 = (j : ℝ) / 6; ring
  · intro t
    constructor
    · rw [Q7_eval]; simp
    · rw [B7_eval]; simp; ring

/-! ### Row 5.6.2: The inner unary theta (`p4:lem:inner`) -/

/-- Auxiliary unary theta `Ψ(ν; τ) = ∑_{m ∈ ℤ} (-1)^m e^{3πi (m + ν)² τ}` (`p4:lem:inner`). -/
noncomputable def innerPsi (ν : ℝ) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, (-1 : ℂ) ^ m * cexp (3 * π * I * (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ)

/-- **Definition / Lemma 5.6.2** (`p4:lem:inner`). Inner unary theta
`Θ_j(ν; τ) = ∑_{t ∈ ν + ℤ} e^{3πi t² τ + πi j t}`. -/
noncomputable def innerTheta (j : ℤ) (ν : ℝ) (τ : ℂ) : ℂ :=
  ∑' m : ℤ,
    cexp (3 * π * I * (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ +
      π * I * (j : ℂ) * (((m : ℝ) + ν : ℝ) : ℂ))

private theorem multipliable_qPochhammerInf_factor (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ ↦ 1 - a * q ^ n) := by
  refine multipliable_one_sub_of_summable ?_
  have hgeom : Summable (fun n : ℕ ↦ ‖a‖ * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  exact hgeom.congr fun n ↦ by rw [norm_mul, norm_pow]

private theorem qPochhammerInf_split3 {q : ℂ} (hq : ‖q‖ < 1) :
    MockTheta.BaileyChain.qPochhammerInf q (q ^ 3) *
        MockTheta.BaileyChain.qPochhammerInf (q ^ 2) (q ^ 3) *
        MockTheta.BaileyChain.qPochhammerInf (q ^ 3) (q ^ 3) =
      MockTheta.BaileyChain.qPochhammerInf q q := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hm1 := multipliable_qPochhammerInf_factor q hq3
  have hm2 := multipliable_qPochhammerInf_factor (q ^ 2) hq3
  have hm3 := multipliable_qPochhammerInf_factor (q ^ 3) hq3
  have hm := multipliable_qPochhammerInf_factor q hq
  have hfin : ∀ K : ℕ,
      (∏ k ∈ Finset.range K, (1 - q * (q ^ 3) ^ k)) *
        (∏ k ∈ Finset.range K, (1 - q ^ 2 * (q ^ 3) ^ k)) *
        (∏ k ∈ Finset.range K, (1 - q ^ 3 * (q ^ 3) ^ k)) =
      ∏ j ∈ Finset.range (3 * K), (1 - q * q ^ j) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      have h3 : 3 * (K + 1) = (3 * K + 2) + 1 := by omega
      rw [h3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      have hp1 : q * (q ^ 3) ^ K = q * q ^ (3 * K) := by rw [← pow_mul]
      have hp2 : q ^ 2 * (q ^ 3) ^ K = q * q ^ (3 * K + 1) := by
        rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
      have hp3 : q ^ 3 * (q ^ 3) ^ K = q * q ^ (3 * K + 2) := by
        rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
      rw [hp1, hp2, hp3]
      calc
        (∏ k ∈ Finset.range K, (1 - q * (q ^ 3) ^ k)) * (1 - q * q ^ (3 * K)) *
            ((∏ k ∈ Finset.range K, (1 - q ^ 2 * (q ^ 3) ^ k)) * (1 - q * q ^ (3 * K + 1))) *
            ((∏ k ∈ Finset.range K, (1 - q ^ 3 * (q ^ 3) ^ k)) * (1 - q * q ^ (3 * K + 2)))
          = ((∏ k ∈ Finset.range K, (1 - q * (q ^ 3) ^ k)) *
              (∏ k ∈ Finset.range K, (1 - q ^ 2 * (q ^ 3) ^ k)) *
              (∏ k ∈ Finset.range K, (1 - q ^ 3 * (q ^ 3) ^ k))) *
            (1 - q * q ^ (3 * K)) * (1 - q * q ^ (3 * K + 1)) * (1 - q * q ^ (3 * K + 2)) := by
              ring
        _ = (∏ j ∈ Finset.range (3 * K), (1 - q * q ^ j)) *
            (1 - q * q ^ (3 * K)) * (1 - q * q ^ (3 * K + 1)) * (1 - q * q ^ (3 * K + 2)) := by
              rw [ih]
  have htL : Filter.Tendsto (fun K : ℕ ↦
      (∏ k ∈ Finset.range K, (1 - q * (q ^ 3) ^ k)) *
        (∏ k ∈ Finset.range K, (1 - q ^ 2 * (q ^ 3) ^ k)) *
        (∏ k ∈ Finset.range K, (1 - q ^ 3 * (q ^ 3) ^ k)))
      Filter.atTop
      (nhds (MockTheta.BaileyChain.qPochhammerInf q (q ^ 3) *
        MockTheta.BaileyChain.qPochhammerInf (q ^ 2) (q ^ 3) *
        MockTheta.BaileyChain.qPochhammerInf (q ^ 3) (q ^ 3))) :=
    (hm1.hasProd.tendsto_prod_nat.mul hm2.hasProd.tendsto_prod_nat).mul
      hm3.hasProd.tendsto_prod_nat
  have htR : Filter.Tendsto (fun K : ℕ ↦ ∏ j ∈ Finset.range (3 * K), (1 - q * q ^ j))
      Filter.atTop (nhds (MockTheta.BaileyChain.qPochhammerInf q q)) :=
    hm.hasProd.tendsto_prod_nat.comp
      (Filter.tendsto_atTop_mono (fun K ↦ by omega : ∀ K : ℕ, K ≤ 3 * K) Filter.tendsto_id)
  have htL' : Filter.Tendsto (fun K : ℕ ↦ ∏ j ∈ Finset.range (3 * K), (1 - q * q ^ j))
      Filter.atTop
      (nhds (MockTheta.BaileyChain.qPochhammerInf q (q ^ 3) *
        MockTheta.BaileyChain.qPochhammerInf (q ^ 2) (q ^ 3) *
        MockTheta.BaileyChain.qPochhammerInf (q ^ 3) (q ^ 3))) :=
    htL.congr hfin
  exact tendsto_nhds_unique htL' htR

/-- **Lemma 5.6.2** (`p4:lem:inner`). Factorisation `Θ_j(ν; τ) = e^{πi j ν} Ψ(ν; τ)` for odd `j`,
periodicity and parity of `Ψ`, and special values `Ψ(±1/6; τ) = η(τ)` and `Ψ(1/2; τ) = 0`. -/
theorem innerTheta_props {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ (j : ℤ), Odd j → ∀ ν : ℝ,
      innerTheta j ν τ = cexp (π * I * (j : ℂ) * (ν : ℂ)) * innerPsi ν τ) ∧
    (∀ ν : ℝ, innerPsi (ν + 1) τ = -innerPsi ν τ) ∧
    (∀ ν : ℝ, innerPsi (-ν) τ = innerPsi ν τ) ∧
    innerPsi (1 / 6) τ = LerchSums.eta τ ∧
    innerPsi (-(1 / 6)) τ = LerchSums.eta τ ∧
    innerPsi (1 / 2) τ = 0 := by
  have h1 : ∀ (j : ℤ), Odd j → ∀ ν : ℝ,
      innerTheta j ν τ = cexp (π * I * (j : ℂ) * (ν : ℂ)) * innerPsi ν τ := by
    intro j hj ν
    unfold innerTheta innerPsi
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hodd : cexp (π * I * (j : ℂ) * (m : ℂ)) = (-1 : ℂ) ^ m := by
      have harg : π * I * (j : ℂ) * (m : ℂ) = ((j * m : ℤ) : ℂ) * (π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      obtain ⟨r, rfl⟩ := hj
      rw [_root_.zpow_mul]
      have hneg1 : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul, zpow_two, zpow_one]
        norm_num
      rw [hneg1]
    rw [← hodd, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : ∀ ν : ℝ, innerPsi (ν + 1) τ = -innerPsi ν τ := by
    intro ν
    unfold innerPsi
    rw [← tsum_neg, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subRight_apply]
    have hsign : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    have harg : ((((m - 1 : ℤ) : ℝ) + (ν + 1) : ℝ) : ℂ) = (((m : ℝ) + ν : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsign, harg]; ring
  have h3 : ∀ ν : ℝ, innerPsi (-ν) τ = innerPsi ν τ := by
    intro ν
    unfold innerPsi
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply]
    have hsign : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
      rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
    have hsq : ((((-m : ℤ) : ℝ) + -ν : ℝ) : ℂ) ^ 2 = (((m : ℝ) + ν : ℝ) : ℂ) ^ 2 := by
      push_cast; ring
    rw [hsign, hsq]
  have h4 : innerPsi (1 / 6) τ = LerchSums.eta τ := by
    set q : ℂ := cexp (2 * π * I * τ)
    have hq0 : q ≠ 0 := Complex.exp_ne_zero _
    have hq : ‖q‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      have hre : (2 * (π : ℂ) * I * τ).re = -2 * π * τ.im := by simp [Complex.mul_re]
      rw [hre]; nlinarith [Real.pi_pos]
    have hq3 : ‖q ^ 3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hjtp := MockTheta.BaileyChain.jacobiTripleProduct (q := q ^ 3) (z := q) hq0 hq3
    have hdiv : q ^ 3 / q = q ^ 2 := by
      rw [show q ^ 3 = q ^ 2 * q by ring, mul_div_cancel_right₀ _ hq0]
    rw [hdiv, qPochhammerInf_split3 hq] at hjtp
    have heta : LerchSums.eta τ =
        cexp (2 * π * I * τ / 24) * MockTheta.BaileyChain.qPochhammerInf q q := by
      unfold LerchSums.eta MockTheta.BaileyChain.qPochhammerInf
      congr 1; refine tprod_congr fun n ↦ ?_; rw [pow_succ']
    rw [heta, ← hjtp, ← tsum_mul_left]
    unfold innerPsi
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply]
    have hsign : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
    have hnonneg : 0 ≤ n * (n - 1) / 2 := by
      have : 0 ≤ n * (n - 1) := by
        rcases le_or_gt n 0 with hn | hn
        · nlinarith
        · nlinarith
      omega
    have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    have htoNat : (((n * (n - 1) / 2).toNat : ℕ) : ℤ) = n * (n - 1) / 2 :=
      Int.toNat_of_nonneg hnonneg
    have hqpow :
        (q ^ 3) ^ (n * (n - 1) / 2).toNat * q ^ n =
          cexp (2 * π * I * τ * (((3 * (n * (n - 1) / 2) + n : ℤ) : ℂ))) := by
      rw [← pow_mul, ← zpow_natCast q (3 * (n * (n - 1) / 2).toNat), ← zpow_add₀ hq0]
      simp only [q]
      rw [← Complex.exp_int_mul]
      congr 1
      have hcast : ((3 * (n * (n - 1) / 2).toNat : ℕ) : ℤ) = 3 * (n * (n - 1) / 2) := by
        rw [Nat.cast_mul, htoNat]; norm_num
      rw [hcast]; push_cast; ring
    have hexp_eq :
        2 * π * I * τ / 24 + 2 * π * I * τ * ((3 * (n * (n - 1) / 2) + n : ℤ) : ℂ) =
          3 * π * I * ((((-n : ℤ) : ℝ) + 1 / 6 : ℝ) : ℂ) ^ 2 * τ := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Int.mul_ediv_cancel_left c (by norm_num)]
      have hC : (2 : ℂ) * (c : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by exact_mod_cast hc.symm
      push_cast
      linear_combination (3 * π * I * τ) * hC
    rw [hsign, ← hexp_eq, Complex.exp_add, ← hqpow]; ring
  have h5 : innerPsi (-(1 / 6)) τ = LerchSums.eta τ := by rw [h3, h4]
  have h6 : innerPsi (1 / 2) τ = 0 := by
    have ha : innerPsi (1 / 2) τ = -innerPsi (-(1 / 2)) τ := by
      have := h2 (-(1 / 2))
      rwa [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at this
    rw [h3] at ha
    have h2z : (2 : ℂ) * innerPsi (1 / 2) τ = 0 := by linear_combination ha
    exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Row 5.6.3: The three `β`-sums for `c₁` (`p4:prop:beta1`) -/

/-- The `β`-sum `Σ^{(i)}_{k, j}(τ)` attached to a cone vector `c` (`p4:prop:beta1`). -/
noncomputable def betaSumSigma (c : Fin 2 → ℝ) (k j : ℤ) (τ : ℂ) : ℂ :=
  ∑' n : Fin 2 → ℤ,
    let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
    ((Real.sign (B7 c ν) * betaFn (-(B7 c ν ^ 2 / Q7 c) * τ.im) : ℝ) : ℂ) *
      cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))

private theorem summable_exp_neg_quad {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-c * ((n : ℝ) + α) ^ 2)) := by
  have hle : ∀ n : ℤ,
      Real.exp (-c * ((n : ℝ) + α) ^ 2) ≤
        Real.exp (c * α ^ 2) * (Real.exp (-(c / 2))) ^ n.natAbs := by
    intro n
    have hq : (n : ℝ) ^ 2 / 2 - α ^ 2 ≤ ((n : ℝ) + α) ^ 2 := by
      have hsq : 0 ≤ ((n : ℝ) + 2 * α) ^ 2 := sq_nonneg _
      nlinarith
    have hnat : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : n.natAbs ≤ n.natAbs ^ 2 := Nat.le_self_pow (by norm_num) n.natAbs
      have h2 : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [← h2]; exact_mod_cast h1
    have hexp : -c * ((n : ℝ) + α) ^ 2 ≤ c * α ^ 2 + (n.natAbs : ℝ) * (-(c / 2)) := by
      nlinarith
    calc
      Real.exp (-c * ((n : ℝ) + α) ^ 2)
        ≤ Real.exp (c * α ^ 2 + (n.natAbs : ℝ) * (-(c / 2))) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (c * α ^ 2) * Real.exp ((n.natAbs : ℝ) * (-(c / 2))) := Real.exp_add _ _
      _ = Real.exp (c * α ^ 2) * (Real.exp (-(c / 2))) ^ n.natAbs := by
            rw [Real.exp_nat_mul]
  have hr0 : 0 ≤ Real.exp (-(c / 2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeomZ : Summable (fun n : ℤ ↦ (Real.exp (-(c / 2))) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one hr0 hr1
    · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using summable_geometric_of_lt_one hr0 hr1
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle
    (hgeomZ.mul_left (Real.exp (c * α ^ 2)))

private theorem summable_RabTerm_norm (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun r : ℤ ↦ ‖LerchSums.RabTerm a b r τ‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (summable_exp_neg_quad (c := π * τ.im) (mul_pos Real.pi_pos hτ) a)
  unfold LerchSums.RabTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_exp]
  have hsgn : |Real.sign ((r : ℝ) + a)| ≤ 1 := by
    rcases lt_trichotomy ((r : ℝ) + a) 0 with h | h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [h, Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have harg_nonneg : 0 ≤ 2 * ((r : ℝ) + a) ^ 2 * τ.im := by positivity
  have hbeta_le : |betaFn (2 * ((r : ℝ) + a) ^ 2 * τ.im)| ≤
      Real.exp (-π * (2 * ((r : ℝ) + a) ^ 2 * τ.im)) := by
    rw [abs_of_nonneg (LerchSums.betaFn_nonneg harg_nonneg)]
    exact LerchSums.betaFn_le_exp harg_nonneg
  have hre : (-π * I * (((r : ℝ) + a : ℝ) : ℂ) ^ 2 * τ -
      2 * π * I * (((r : ℝ) + a : ℝ) : ℂ) * (b : ℂ)).re =
      π * ((r : ℝ) + a) ^ 2 * τ.im := by
    have hrewrite :
        -π * I * (((r : ℝ) + a : ℝ) : ℂ) ^ 2 * τ -
            2 * π * I * (((r : ℝ) + a : ℝ) : ℂ) * (b : ℂ) =
          ((π * ((r : ℝ) + a) ^ 2 : ℝ) : ℂ) * (-I * τ) +
            ((-2 * π * ((r : ℝ) + a) * b : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hrewrite, Complex.add_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hre]
  calc
    |Real.sign ((r : ℝ) + a)| * |betaFn (2 * ((r : ℝ) + a) ^ 2 * τ.im)| *
        Real.exp (π * ((r : ℝ) + a) ^ 2 * τ.im)
      ≤ 1 * Real.exp (-π * (2 * ((r : ℝ) + a) ^ 2 * τ.im)) *
          Real.exp (π * ((r : ℝ) + a) ^ 2 * τ.im) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul hsgn hbeta_le (abs_nonneg _) zero_le_one
    _ = Real.exp (-(π * τ.im) * ((r : ℝ) + a) ^ 2) := by
          rw [one_mul, ← Real.exp_add]; congr 1; ring

private theorem summable_innerThetaTerm_norm (j : ℤ) (ν : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun ξ : ℤ ↦
      ‖cexp (3 * π * I * (((ξ : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ +
        π * I * (j : ℂ) * (((ξ : ℝ) + ν : ℝ) : ℂ))‖) := by
  have hnorm : ∀ ξ : ℤ,
      ‖cexp (3 * π * I * (((ξ : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ +
        π * I * (j : ℂ) * (((ξ : ℝ) + ν : ℝ) : ℂ))‖ =
      Real.exp (-(3 * π * τ.im) * ((ξ : ℝ) + ν) ^ 2) := by
    intro ξ
    rw [Complex.norm_exp]
    congr 1
    have hrewrite :
        3 * π * I * (((ξ : ℝ) + ν : ℝ) : ℂ) ^ 2 * τ +
            π * I * (j : ℂ) * (((ξ : ℝ) + ν : ℝ) : ℂ) =
          ((3 * π * ((ξ : ℝ) + ν) ^ 2 : ℝ) : ℂ) * (I * τ) +
            ((π * (j : ℝ) * ((ξ : ℝ) + ν) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hrewrite, Complex.add_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [hnorm]
  exact summable_exp_neg_quad (c := 3 * π * τ.im) (by positivity) ν

private theorem betaSumSigma_c1_eq (k j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    betaSumSigma c1 k j τ =
      -∑ mIdx : Fin 3,
        let m : ℤ := (mIdx.1 : ℤ) + 1
        Rab ((14 * (m : ℝ) - (k : ℝ)) / 42) (-((j : ℝ) / 2)) (21 * τ) *
          innerTheta j (7 * ((k : ℝ) / 14 - (m : ℝ)) / 3) τ := by
  let e : Fin 3 × (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun ⟨mIdx, (r, ξ)⟩ ↦
        ![-((mIdx.1 : ℤ) + 1) - 3 * r, -((mIdx.1 : ℤ) + 1) + 4 * r + ξ]
      invFun := fun n ↦
        let m0 : ℤ := (-n 0 - 1) % 3
        let r : ℤ := (-n 0 - 1) / 3
        (⟨m0.toNat, by omega⟩, (r, n 1 + (m0 + 1) - 4 * r))
      left_inv := fun ⟨⟨m0, hm0⟩, (r, ξ)⟩ ↦ by
        dsimp only
        have h0 : ![-(↑m0 + 1) - 3 * r, -(↑m0 + 1) + 4 * r + ξ] 0 = -((m0 : ℤ) + 1) - 3 * r := rfl
        have h1 : ![-(↑m0 + 1) - 3 * r, -(↑m0 + 1) + 4 * r + ξ] 1 = -((m0 : ℤ) + 1) + 4 * r + ξ :=
          rfl
        have hrem : (-(-((m0 : ℤ) + 1) - 3 * r) - 1) % 3 = (m0 : ℤ) := by omega
        have hdiv : (-(-((m0 : ℤ) + 1) - 3 * r) - 1) / 3 = r := by omega
        refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
        · dsimp only; rw [h0, hrem]; exact Int.toNat_natCast m0
        · dsimp only; rw [h0, hdiv]
        · dsimp only; rw [h0, h1, hrem, hdiv]; ring
      right_inv := fun n ↦ by
        dsimp only
        have hm0_nn : 0 ≤ (-n 0 - 1) % 3 := Int.emod_nonneg _ (by norm_num)
        have hm0_eq : (((-n 0 - 1) % 3).toNat : ℤ) = (-n 0 - 1) % 3 := Int.toNat_of_nonneg hm0_nn
        ext i; fin_cases i
        · change -(((((-n 0 - 1) % 3).toNat : ℕ) : ℤ) + 1) - 3 * ((-n 0 - 1) / 3) = n 0
          rw [hm0_eq]; omega
        · change -(((((-n 0 - 1) % 3).toNat : ℕ) : ℤ) + 1) + 4 * ((-n 0 - 1) / 3) +
              (n 1 + ((-n 0 - 1) % 3 + 1) - 4 * ((-n 0 - 1) / 3)) = n 1
          rw [hm0_eq]; ring }
  let g : (Fin 2 → ℤ) → ℂ := fun n ↦
    let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
    ((Real.sign (B7 c1 ν) * betaFn (-(B7 c1 ν ^ 2 / Q7 c1) * τ.im) : ℝ) : ℂ) *
      cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))
  have hQc1 : Q7 c1 = -(21 / 2 : ℝ) := A7_facts.2.2.2.2.1
  have hfactor : ∀ (mIdx : Fin 3) (r ξ : ℤ),
      g (e (mIdx, (r, ξ))) =
        -(LerchSums.RabTerm ((14 * (((mIdx.1 : ℤ) + 1 : ℤ) : ℝ) - (k : ℝ)) / 42)
            (-((j : ℝ) / 2)) r (21 * τ) *
          cexp (3 * π * I *
              (((ξ : ℝ) + 7 * ((k : ℝ) / 14 - (((mIdx.1 : ℤ) + 1 : ℤ) : ℝ)) / 3 : ℝ) : ℂ) ^ 2 * τ +
            π * I * (j : ℂ) *
              (((ξ : ℝ) + 7 * ((k : ℝ) / 14 - (((mIdx.1 : ℤ) + 1 : ℤ) : ℝ)) / 3 : ℝ) : ℂ))) := by
    intro mIdx r ξ
    set m : ℤ := (mIdx.1 : ℤ) + 1
    set lam : ℝ := (k : ℝ) / 14 - (m : ℝ)
    set a : ℝ := (14 * (m : ℝ) - (k : ℝ)) / 42
    set t : ℝ := (r : ℝ) + a
    set s : ℝ := (ξ : ℝ) + 7 * lam / 3
    set ν : Fin 2 → ℝ := aVec k + fun i ↦ ((e (mIdx, (r, ξ)) i : ℤ) : ℝ)
    have hν0 : ν 0 = -3 * t := by
      simp only [ν, aVec, e7, e, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one]
      simp only [t, a, m]; push_cast; ring
    have hν1 : ν 1 = 4 * t + s := by
      simp only [ν, aVec, e7, e, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
      simp only [t, s, a, lam, m]; push_cast; ring
    have hBc1 : B7 c1 ν = -21 * t := by rw [B7_c1_left, hν0]; ring
    have hQν : Q7 ν = -(21 / 2 : ℝ) * t ^ 2 + (3 / 2 : ℝ) * s ^ 2 := by
      rw [Q7_eval, hν0, hν1]; ring
    have hBν : B7 ν (aVec j) = (j : ℝ) * t / 2 + (j : ℝ) * s / 2 := by
      rw [B7_eval, hν0, hν1]
      simp only [aVec, e7, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]
      ring
    have hsgn : Real.sign (B7 c1 ν) = -Real.sign t := by
      rw [hBc1]
      rcases lt_trichotomy t 0 with h | h | h
      · rw [Real.sign_of_pos (by linarith), Real.sign_of_neg h]; ring
      · rw [h, mul_zero, Real.sign_zero, neg_zero]
      · rw [Real.sign_of_neg (by linarith), Real.sign_of_pos h]
    have hbeta_arg : -(B7 c1 ν ^ 2 / Q7 c1) * τ.im = 2 * t ^ 2 * (21 * τ).im := by
      rw [hBc1, hQc1]
      have him : (21 * τ).im = 21 * τ.im := by simp [Complex.mul_im]
      rw [him]; ring
    have hexp_eq :
        2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ) =
          (-π * I * (t : ℂ) ^ 2 * (21 * τ) - 2 * π * I * (t : ℂ) * ((-((j : ℝ) / 2) : ℝ) : ℂ)) +
          (3 * π * I * (s : ℂ) ^ 2 * τ + π * I * (j : ℂ) * (s : ℂ)) := by
      rw [hQν, hBν]; push_cast; ring
    change ((Real.sign (B7 c1 ν) * betaFn (-(B7 c1 ν ^ 2 / Q7 c1) * τ.im) : ℝ) : ℂ) *
        cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ)) =
      -(LerchSums.RabTerm a (-((j : ℝ) / 2)) r (21 * τ) *
        cexp (3 * π * I * (s : ℂ) ^ 2 * τ + π * I * (j : ℂ) * (s : ℂ)))
    unfold LerchSums.RabTerm
    rw [hsgn, hbeta_arg, hexp_eq, Complex.exp_add]
    simp only [t, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have hsum_inner : ∀ mIdx : Fin 3,
      Summable (fun p : ℤ × ℤ ↦ g (e (mIdx, p))) := by
    intro mIdx
    have h21τ : 0 < (21 * τ).im := by
      have : (21 * τ).im = 21 * τ.im := by simp [Complex.mul_im]
      linarith
    have hs1 := summable_RabTerm_norm ((14 * (((mIdx.1 : ℤ) + 1 : ℤ) : ℝ) - (k : ℝ)) / 42)
      (-((j : ℝ) / 2)) h21τ
    have hs2 := summable_innerThetaTerm_norm j
      (7 * ((k : ℝ) / 14 - (((mIdx.1 : ℤ) + 1 : ℤ) : ℝ)) / 3) hτ
    have hprod := hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm (hprod.congr fun p ↦ ?_)
    rw [hfactor mIdx p.1 p.2, norm_neg, norm_mul]
  have hsum_all : Summable (fun x : Fin 3 × (ℤ × ℤ) ↦ g (e x)) := by
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ?_)
    exact ⟨fun mIdx ↦ (hsum_inner mIdx).norm, (hasSum_fintype _).summable⟩
  change ∑' n : Fin 2 → ℤ, g n = _
  rw [← e.tsum_eq g, hsum_all.tsum_prod, tsum_fintype, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun mIdx _ ↦ ?_
  rw [(hsum_inner mIdx).tsum_prod]
  simp_rw [hfactor mIdx, tsum_neg, tsum_mul_left]
  rw [tsum_mul_right]
  rfl

private theorem innerPsi_add_int {τ : ℂ} (hτ : 0 < τ.im) (ν : ℝ) (n : ℤ) :
    innerPsi (ν + (n : ℝ)) τ = (-1 : ℂ) ^ n * innerPsi ν τ := by
  have hstep := (innerTheta_props hτ).2.1
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : ν + (((k : ℤ) + 1 : ℤ) : ℝ) = (ν + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, hstep, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
  | pred k ih =>
    have h1 : ν + ((-k : ℤ) : ℝ) = (ν + ((-k - 1 : ℤ) : ℝ)) + 1 := by push_cast; ring
    have h2 := hstep (ν + ((-k - 1 : ℤ) : ℝ))
    rw [← h1, ih] at h2
    have hsign : (-1 : ℂ) ^ (-((k : ℤ)) - 1) = -((-1 : ℂ) ^ (-(k : ℤ))) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    rw [hsign]
    linear_combination h2

/-- **Proposition 5.6.3** (`p4:prop:beta1`). Explicit evaluation of `Σ^{(1)}_{1,1}`,
`Σ^{(1)}_{3,5}`, and `Σ^{(1)}_{5,3}` in terms of `η(τ)` and `R_{a, b}(21τ)`. -/
theorem betaSum_c1 {τ : ℂ} (hτ : 0 < τ.im) :
    betaSumSigma c1 1 1 τ =
      -LerchSums.eta τ *
        (zeta 12 ^ (-1 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * τ) +
          zeta 12 * Rab (41 / 42) (-(1 / 2)) (21 * τ)) ∧
    betaSumSigma c1 3 5 τ =
      -LerchSums.eta τ *
        (zeta 12 ^ (5 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * τ) +
          zeta 12 ^ (-5 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * τ)) ∧
    betaSumSigma c1 5 3 τ =
      -LerchSums.eta τ *
        (zeta 4 * Rab (23 / 42) (-(3 / 2)) (21 * τ) +
          zeta 4 ^ (-1 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * τ)) := by
  obtain ⟨hTh, _, _, hPsi_pos, hPsi_neg, hPsi_half⟩ := innerTheta_props hτ
  have hcexp_twopi : ∀ n : ℤ, cexp (((n : ℤ) : ℂ) * (2 * π * I)) = 1 := fun n ↦ by
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
  have hzeta_eq : ∀ (N : ℕ) (a : ℤ),
      zeta N ^ a = cexp (2 * π * I * (a : ℂ) / (N : ℂ)) := by
    intro N a; unfold zeta; rw [← Complex.exp_int_mul]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Case (1, 1)
    rw [betaSumSigma_c1_eq 1 1 hτ, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    rw [hTh 1 ⟨0, by norm_num⟩, hTh 1 ⟨0, by norm_num⟩, hTh 1 ⟨0, by norm_num⟩]
    have hp1 : innerPsi (-(13 / 6)) τ = LerchSums.eta τ := by
      rw [show -(13 / 6 : ℝ) = -(1 / 6) + ((-2 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_neg]
      norm_num
    have hp2 : innerPsi (-(9 / 2)) τ = 0 := by
      rw [show -(9 / 2 : ℝ) = 1 / 2 + ((-5 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_half, mul_zero]
    have hp3 : innerPsi (-(41 / 6)) τ = -LerchSums.eta τ := by
      rw [show -(41 / 6 : ℝ) = 1 / 6 + ((-7 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_pos]
      norm_num
    have he1 : cexp (π * I * ((1 : ℤ) : ℂ) * ((-(13 / 6 : ℝ) : ℝ) : ℂ)) = (zeta 12)⁻¹ := by
      rw [← _root_.zpow_neg_one, hzeta_eq]
      have harg : π * I * ((1 : ℤ) : ℂ) * ((-(13 / 6 : ℝ) : ℝ) : ℂ) =
          2 * π * I * ((-1 : ℤ) : ℂ) / ((12 : ℕ) : ℂ) + ((-1 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, hcexp_twopi (-1), mul_one]
    have he3 : cexp (π * I * ((1 : ℤ) : ℂ) * ((-(41 / 6 : ℝ) : ℝ) : ℂ)) = -zeta 12 := by
      unfold zeta
      have harg : π * I * ((1 : ℤ) : ℂ) * ((-(41 / 6 : ℝ) : ℝ) : ℂ) =
          2 * π * I / ((12 : ℕ) : ℂ) + π * I + ((-4 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, hcexp_twopi (-4)]; ring
    rw [hp1, hp2, hp3, he1, he3]
    ring
  · -- Case (3, 5)
    rw [betaSumSigma_c1_eq 3 5 hτ, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    rw [hTh 5 ⟨2, by norm_num⟩, hTh 5 ⟨2, by norm_num⟩, hTh 5 ⟨2, by norm_num⟩]
    have hp1 : innerPsi (-(11 / 6)) τ = LerchSums.eta τ := by
      rw [show -(11 / 6 : ℝ) = 1 / 6 + ((-2 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_pos]
      norm_num
    have hp2 : innerPsi (-(25 / 6)) τ = LerchSums.eta τ := by
      rw [show -(25 / 6 : ℝ) = -(1 / 6) + ((-4 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_neg]
      norm_num
    have hp3 : innerPsi (-(13 / 2)) τ = 0 := by
      rw [show -(13 / 2 : ℝ) = 1 / 2 + ((-7 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_half, mul_zero]
    have he1 : cexp (π * I * ((5 : ℤ) : ℂ) * ((-(11 / 6 : ℝ) : ℝ) : ℂ)) = zeta 12 ^ (5 : ℕ) := by
      rw [← zpow_natCast, hzeta_eq]
      have harg : π * I * ((5 : ℤ) : ℂ) * ((-(11 / 6 : ℝ) : ℝ) : ℂ) =
          2 * π * I * (((5 : ℕ) : ℤ) : ℂ) / ((12 : ℕ) : ℂ) + ((-5 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, hcexp_twopi (-5), mul_one]
    have he2 : cexp (π * I * ((5 : ℤ) : ℂ) * ((-(25 / 6 : ℝ) : ℝ) : ℂ)) =
        (zeta 12 ^ (5 : ℕ))⁻¹ := by
      rw [← zpow_natCast, ← _root_.zpow_neg, hzeta_eq]
      have harg : π * I * ((5 : ℤ) : ℂ) * ((-(25 / 6 : ℝ) : ℝ) : ℂ) =
          2 * π * I * ((-((5 : ℕ) : ℤ) : ℤ) : ℂ) / ((12 : ℕ) : ℂ) +
            ((-10 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, hcexp_twopi (-10), mul_one]
    rw [hp1, hp2, hp3, he1, he2]
    ring
  · -- Case (5, 3)
    rw [betaSumSigma_c1_eq 5 3 hτ, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    rw [hTh 3 ⟨1, by norm_num⟩, hTh 3 ⟨1, by norm_num⟩, hTh 3 ⟨1, by norm_num⟩]
    have hp1 : innerPsi (-(3 / 2)) τ = 0 := by
      rw [show -(3 / 2 : ℝ) = 1 / 2 + ((-2 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_half, mul_zero]
    have hp2 : innerPsi (-(23 / 6)) τ = LerchSums.eta τ := by
      rw [show -(23 / 6 : ℝ) = 1 / 6 + ((-4 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_pos]
      norm_num
    have hp3 : innerPsi (-(37 / 6)) τ = LerchSums.eta τ := by
      rw [show -(37 / 6 : ℝ) = -(1 / 6) + ((-6 : ℤ) : ℝ) by norm_num,
        innerPsi_add_int hτ, hPsi_neg]
      norm_num
    have he2 : cexp (π * I * ((3 : ℤ) : ℂ) * ((-(23 / 6 : ℝ) : ℝ) : ℂ)) = zeta 4 := by
      unfold zeta
      have harg : π * I * ((3 : ℤ) : ℂ) * ((-(23 / 6 : ℝ) : ℝ) : ℂ) =
          2 * π * I / ((4 : ℕ) : ℂ) + ((-6 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, hcexp_twopi (-6), mul_one]
    have he3 : cexp (π * I * ((3 : ℤ) : ℂ) * ((-(37 / 6 : ℝ) : ℝ) : ℂ)) = (zeta 4)⁻¹ := by
      rw [← _root_.zpow_neg_one, hzeta_eq]
      have harg : π * I * ((3 : ℤ) : ℂ) * ((-(37 / 6 : ℝ) : ℝ) : ℂ) =
          2 * π * I * ((-1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) + ((-9 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, hcexp_twopi (-9), mul_one]
    rw [hp1, hp2, hp3, he2, he3]
    ring

/-! ### Row 5.6.4: The swap symmetry (`p4:lem:swap`) -/

/-- Coordinate swap `σ(x₁, x₂) = (x₂, x₁)` (`p4:lem:swap`). -/
def swapVec (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, x 0]

/-- Matrix representation of the coordinate swap `σ`. -/
def swapMat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, 0]

/-- **Lemma 5.6.4** (`p4:lem:swap`). `σᵀ A₇ σ = A₇`, `σ e = e`, `σ c₂ = -c₁`, and consequently
`Σ^{(2)}_{k, j}(τ) = -Σ^{(1)}_{k, j}(τ)` for all `k, j : ℤ` and `τ ∈ ℍ`. -/
theorem sigma_swap :
    swapMat.transpose * A7 * swapMat = A7 ∧
    swapVec e7 = e7 ∧
    swapVec c2 = -c1 ∧
    ∀ (k j : ℤ) {τ : ℂ}, 0 < τ.im →
      betaSumSigma c2 k j τ = -betaSumSigma c1 k j τ := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> simp [swapVec, c1, c2]
  · intro k j τ _hτ
    let eSwap : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
      { toFun := fun n ↦ ![n 1, n 0]
        invFun := fun n ↦ ![n 1, n 0]
        left_inv := fun n ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun n ↦ by ext i; fin_cases i <;> rfl }
    unfold betaSumSigma
    rw [← eSwap.tsum_eq, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    set ν1 : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
    set ν2 : Fin 2 → ℝ := aVec k + fun i ↦ ((eSwap n i : ℤ) : ℝ)
    have h0 : ν2 0 = ν1 1 := by
      change (k : ℝ) / 14 * 1 + (n 1 : ℝ) = (k : ℝ) / 14 * 1 + (n 1 : ℝ); rfl
    have h1 : ν2 1 = ν1 0 := by
      change (k : ℝ) / 14 * 1 + (n 0 : ℝ) = (k : ℝ) / 14 * 1 + (n 0 : ℝ); rfl
    have hBc2 : B7 c2 ν2 = -B7 c1 ν1 := by
      rw [B7_eval, B7_c1_left, h0, h1]
      simp only [c2, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hQc : Q7 c2 = Q7 c1 := by
      rw [A7_facts.2.2.2.2.1, A7_facts.2.2.2.2.2.1]
    have hQ : Q7 ν2 = Q7 ν1 := by rw [Q7_eval, Q7_eval, h0, h1]; ring
    have hB : B7 ν2 (aVec j) = B7 ν1 (aVec j) := by
      rw [B7_eval, B7_eval, h0, h1]
      simp only [aVec, e7, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]
      ring
    have hsgn : Real.sign (-B7 c1 ν1) = -Real.sign (B7 c1 ν1) := by
      rcases lt_trichotomy (B7 c1 ν1) 0 with h | h | h
      · rw [Real.sign_of_pos (by linarith), Real.sign_of_neg h]; ring
      · rw [h, neg_zero, Real.sign_zero, neg_zero]
      · rw [Real.sign_of_neg (by linarith), Real.sign_of_pos h]
    dsimp only
    rw [hBc2, hQc, hQ, hB, hsgn, neg_sq]
    push_cast; ring

/-! ### Row 5.6.5: The completion identities (`p4:thm:completion`) -/

private theorem summable_betaSum_c1 (k j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : Fin 2 → ℤ ↦
      let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
      ((Real.sign (B7 c1 ν) * betaFn (-(B7 c1 ν ^ 2 / Q7 c1) * τ.im) : ℝ) : ℂ) *
        cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))) := by
  let e : Fin 3 × (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun ⟨mIdx, (r, ξ)⟩ ↦
        ![-((mIdx.1 : ℤ) + 1) - 3 * r, -((mIdx.1 : ℤ) + 1) + 4 * r + ξ]
      invFun := fun n ↦
        let m0 : ℤ := (-n 0 - 1) % 3
        let r : ℤ := (-n 0 - 1) / 3
        (⟨m0.toNat, by omega⟩, (r, n 1 + (m0 + 1) - 4 * r))
      left_inv := fun ⟨⟨m0, hm0⟩, (r, ξ)⟩ ↦ by
        dsimp only
        have h0 : ![-(↑m0 + 1) - 3 * r, -(↑m0 + 1) + 4 * r + ξ] 0 = -((m0 : ℤ) + 1) - 3 * r := rfl
        have h1 : ![-(↑m0 + 1) - 3 * r, -(↑m0 + 1) + 4 * r + ξ] 1 = -((m0 : ℤ) + 1) + 4 * r + ξ :=
          rfl
        have hrem : (-(-((m0 : ℤ) + 1) - 3 * r) - 1) % 3 = (m0 : ℤ) := by omega
        have hdiv : (-(-((m0 : ℤ) + 1) - 3 * r) - 1) / 3 = r := by omega
        refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
        · dsimp only; rw [h0, hrem]; exact Int.toNat_natCast m0
        · dsimp only; rw [h0, hdiv]
        · dsimp only; rw [h0, h1, hrem, hdiv]; ring
      right_inv := fun n ↦ by
        dsimp only
        have hm0_nn : 0 ≤ (-n 0 - 1) % 3 := Int.emod_nonneg _ (by norm_num)
        have hm0_eq : (((-n 0 - 1) % 3).toNat : ℤ) = (-n 0 - 1) % 3 := Int.toNat_of_nonneg hm0_nn
        ext i; fin_cases i
        · change -(((((-n 0 - 1) % 3).toNat : ℕ) : ℤ) + 1) - 3 * ((-n 0 - 1) / 3) = n 0
          rw [hm0_eq]; omega
        · change -(((((-n 0 - 1) % 3).toNat : ℕ) : ℤ) + 1) + 4 * ((-n 0 - 1) / 3) +
              (n 1 + ((-n 0 - 1) % 3 + 1) - 4 * ((-n 0 - 1) / 3)) = n 1
          rw [hm0_eq]; ring }
  rw [← e.summable_iff]
  have hQc1 : Q7 c1 = -(21 / 2 : ℝ) := A7_facts.2.2.2.2.1
  have h21τ : 0 < (21 * τ).im := by
    have : (21 * τ).im = 21 * τ.im := by simp [Complex.mul_im]
    linarith
  refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ?_)
  refine ⟨fun mIdx ↦ ?_, (hasSum_fintype _).summable⟩
  have hs1 := summable_RabTerm_norm ((14 * (((mIdx.1 : ℤ) + 1 : ℤ) : ℝ) - (k : ℝ)) / 42)
    (-((j : ℝ) / 2)) h21τ
  have hs2 := summable_innerThetaTerm_norm j
    (7 * ((k : ℝ) / 14 - (((mIdx.1 : ℤ) + 1 : ℤ) : ℝ)) / 3) hτ
  have hprod := hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine hprod.congr fun ⟨r, ξ⟩ ↦ ?_
  set m : ℤ := (mIdx.1 : ℤ) + 1
  set lam : ℝ := (k : ℝ) / 14 - (m : ℝ)
  set a : ℝ := (14 * (m : ℝ) - (k : ℝ)) / 42
  set t : ℝ := (r : ℝ) + a
  set s : ℝ := (ξ : ℝ) + 7 * lam / 3
  set ν : Fin 2 → ℝ := aVec k + fun i ↦ ((e (mIdx, (r, ξ)) i : ℤ) : ℝ)
  have hν0 : ν 0 = -3 * t := by
    simp only [ν, aVec, e7, e, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one]
    simp only [t, a, m]; push_cast; ring
  have hν1 : ν 1 = 4 * t + s := by
    simp only [ν, aVec, e7, e, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    simp only [t, s, a, lam, m]; push_cast; ring
  have hBc1 : B7 c1 ν = -21 * t := by rw [B7_c1_left, hν0]; ring
  have hQν : Q7 ν = -(21 / 2 : ℝ) * t ^ 2 + (3 / 2 : ℝ) * s ^ 2 := by
    rw [Q7_eval, hν0, hν1]; ring
  have hBν : B7 ν (aVec j) = (j : ℝ) * t / 2 + (j : ℝ) * s / 2 := by
    rw [B7_eval, hν0, hν1]
    simp only [aVec, e7, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    ring
  have hsgn : Real.sign (B7 c1 ν) = -Real.sign t := by
    rw [hBc1]
    rcases lt_trichotomy t 0 with h | h | h
    · rw [Real.sign_of_pos (by linarith), Real.sign_of_neg h]; ring
    · rw [h, mul_zero, Real.sign_zero, neg_zero]
    · rw [Real.sign_of_neg (by linarith), Real.sign_of_pos h]
  have hbeta_arg : -(B7 c1 ν ^ 2 / Q7 c1) * τ.im = 2 * t ^ 2 * (21 * τ).im := by
    rw [hBc1, hQc1]
    have him : (21 * τ).im = 21 * τ.im := by simp [Complex.mul_im]
    rw [him]; ring
  have hexp_eq :
      2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ) =
        (-π * I * (t : ℂ) ^ 2 * (21 * τ) - 2 * π * I * (t : ℂ) * ((-((j : ℝ) / 2) : ℝ) : ℂ)) +
        (3 * π * I * (s : ℂ) ^ 2 * τ + π * I * (j : ℂ) * (s : ℂ)) := by
    rw [hQν, hBν]; push_cast; ring
  have hterm :
      ((Real.sign (B7 c1 ν) * betaFn (-(B7 c1 ν ^ 2 / Q7 c1) * τ.im) : ℝ) : ℂ) *
          cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ)) =
        -(LerchSums.RabTerm a (-((j : ℝ) / 2)) r (21 * τ) *
          cexp (3 * π * I * (s : ℂ) ^ 2 * τ + π * I * (j : ℂ) * (s : ℂ))) := by
    unfold LerchSums.RabTerm
    rw [hsgn, hbeta_arg, hexp_eq, Complex.exp_add]
    simp only [t, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  dsimp only [Function.comp_apply]
  rw [hterm, norm_neg, norm_mul]

private theorem summable_betaSum_c2 (k j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : Fin 2 → ℤ ↦
      let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
      ((Real.sign (B7 c2 ν) * betaFn (-(B7 c2 ν ^ 2 / Q7 c2) * τ.im) : ℝ) : ℂ) *
        cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))) := by
  let eSwap : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun n ↦ ![n 1, n 0]
      invFun := fun n ↦ ![n 1, n 0]
      left_inv := fun n ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun n ↦ by ext i; fin_cases i <;> rfl }
  rw [← eSwap.summable_iff]
  refine (summable_betaSum_c1 k j hτ).neg.congr fun n ↦ ?_
  set ν1 : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
  set ν2 : Fin 2 → ℝ := aVec k + fun i ↦ ((eSwap n i : ℤ) : ℝ)
  have h0 : ν2 0 = ν1 1 := rfl
  have h1 : ν2 1 = ν1 0 := rfl
  have hBc2 : B7 c2 ν2 = -B7 c1 ν1 := by
    rw [B7_eval, B7_c1_left, h0, h1]
    simp only [c2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hQc : Q7 c2 = Q7 c1 := by rw [A7_facts.2.2.2.2.1, A7_facts.2.2.2.2.2.1]
  have hQ : Q7 ν2 = Q7 ν1 := by rw [Q7_eval, Q7_eval, h0, h1]; ring
  have hB : B7 ν2 (aVec j) = B7 ν1 (aVec j) := by
    rw [B7_eval, B7_eval, h0, h1]
    simp only [aVec, e7, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    ring
  have hsgn : Real.sign (-B7 c1 ν1) = -Real.sign (B7 c1 ν1) := by
    rcases lt_trichotomy (B7 c1 ν1) 0 with h | h | h
    · rw [Real.sign_of_pos (by linarith), Real.sign_of_neg h]; ring
    · rw [h, neg_zero, Real.sign_zero, neg_zero]
    · rw [Real.sign_of_neg (by linarith), Real.sign_of_pos h]
  dsimp only [Function.comp_apply, Pi.neg_apply]
  rw [hBc2, hQc, hQ, hB, hsgn, neg_sq]
  push_cast; ring

private theorem summable_signpart (k j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : Fin 2 → ℤ ↦
      let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
      ((Real.sign (B7 ν c1) - Real.sign (B7 ν c2) : ℝ) : ℂ) *
        cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))) := by
  let e2 : ℤ × ℤ ≃ (Fin 2 → ℤ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun n ↦ (n 0, n 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun n ↦ by ext i; fin_cases i <;> rfl }
  rw [← e2.summable_iff]
  have hu := summable_exp_neg_quad (c := 3 * π * τ.im) (by positivity) ((k : ℝ) / 14)
  have hprod : Summable (fun p : ℤ × ℤ ↦
      2 * (Real.exp (-(3 * π * τ.im) * ((p.1 : ℝ) + (k : ℝ) / 14) ^ 2) *
        Real.exp (-(3 * π * τ.im) * ((p.2 : ℝ) + (k : ℝ) / 14) ^ 2))) :=
    (hu.mul_of_nonneg hu (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left 2
  refine Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod)
  dsimp only [Function.comp_apply]
  set ν : Fin 2 → ℝ := aVec k + fun i ↦ ((e2 p i : ℤ) : ℝ)
  have hν0 : ν 0 = (p.1 : ℝ) + (k : ℝ) / 14 := by
    simp only [ν, aVec, e7, e2, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one]; ring
  have hν1 : ν 1 = (p.2 : ℝ) + (k : ℝ) / 14 := by
    simp only [ν, aVec, e7, e2, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]; ring
  have hsign := A7_facts.2.2.2.2.2.2.2.2.2.2.2.1 ν
  rw [hsign]
  by_cases hsame : 0 ≤ ν 0 * ν 1
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ)).re =
        -2 * π * Q7 ν * τ.im := by
      have hrew : 2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ) =
          ((2 * π * Q7 ν : ℝ) : ℂ) * (I * τ) + ((2 * π * B7 ν (aVec j) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hrew, Complex.add_re, Complex.mul_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.mul_im]
      ring
    rw [hre]
    have hQge : (3 / 2 : ℝ) * (ν 0 ^ 2 + ν 1 ^ 2) ≤ Q7 ν := by
      rw [Q7_eval]; nlinarith
    have habs2 : |Real.sign (ν 0) + Real.sign (ν 1)| ≤ 2 := by
      have hs : ∀ x : ℝ, |Real.sign x| ≤ 1 := fun x ↦ by
        rcases lt_trichotomy x 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      calc
        |Real.sign (ν 0) + Real.sign (ν 1)| ≤ |Real.sign (ν 0)| + |Real.sign (ν 1)| :=
            abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (hs (ν 0)) (hs (ν 1))
        _ = 2 := by norm_num
    have hexp :
        Real.exp (-2 * π * Q7 ν * τ.im) ≤
          Real.exp (-(3 * π * τ.im) * ((p.1 : ℝ) + (k : ℝ) / 14) ^ 2) *
            Real.exp (-(3 * π * τ.im) * ((p.2 : ℝ) + (k : ℝ) / 14) ^ 2) := by
      rw [← Real.exp_add, ← hν0, ← hν1]
      refine Real.exp_le_exp.mpr ?_
      have hpi : 0 < π * τ.im := mul_pos Real.pi_pos hτ
      nlinarith
    exact mul_le_mul habs2 hexp (Real.exp_pos _).le (by norm_num)
  · push Not at hsame
    have hs0 : Real.sign (ν 0) + Real.sign (ν 1) = 0 := by
      rcases lt_trichotomy (ν 0) 0 with h0 | h0 | h0
      · have h1 : 0 < ν 1 := by nlinarith
        rw [Real.sign_of_neg h0, Real.sign_of_pos h1]; ring
      · rw [h0, zero_mul] at hsame; linarith
      · have h1 : ν 1 < 0 := by nlinarith
        rw [Real.sign_of_pos h0, Real.sign_of_neg h1]; ring
    rw [hs0, Complex.ofReal_zero, zero_mul, norm_zero]; positivity

private theorem vth7_decomp (k j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth7 k j τ =
      (∑' n : Fin 2 → ℤ,
        let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
        ((Real.sign (B7 ν c1) - Real.sign (B7 ν c2) : ℝ) : ℂ) *
          cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))) -
      2 * betaSumSigma c1 k j τ := by
  have hQc1 : Q7 c1 < 0 := by rw [A7_facts.2.2.2.2.1]; norm_num
  have hQc2 : Q7 c2 < 0 := by rw [A7_facts.2.2.2.2.2.1]; norm_num
  have hsqrt1 : 0 < Real.sqrt (-Q7 c1) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt2 : 0 < Real.sqrt (-Q7 c2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrtτ : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr hτ
  have hterm : ∀ n : Fin 2 → ℤ,
      let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
      IndefiniteTheta.indefWeight A7 c1 c2 ν τ *
          cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ)) =
        (((Real.sign (B7 ν c1) - Real.sign (B7 ν c2) : ℝ) : ℂ) *
            cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ)) -
          ((Real.sign (B7 c1 ν) * betaFn (-(B7 c1 ν ^ 2 / Q7 c1) * τ.im) : ℝ) : ℂ) *
            cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))) +
        ((Real.sign (B7 c2 ν) * betaFn (-(B7 c2 ν ^ 2 / Q7 c2) * τ.im) : ℝ) : ℂ) *
          cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ)) := by
    intro n ν
    unfold IndefiniteTheta.indefWeight IndefiniteTheta.indefWeightSingle
    have hq1 : IndefiniteTheta.quadForm A7 c1 < 0 := hQc1
    have hq2 : IndefiniteTheta.quadForm A7 c2 < 0 := hQc2
    simp only [hq1, hq2, ↓reduceIte]
    rw [LerchSums.errE_eq_sgn_beta, LerchSums.errE_eq_sgn_beta]
    have hsym1 : B7 c1 ν = B7 ν c1 := by rw [B7_eval, B7_eval]; ring
    have hsym2 : B7 c2 ν = B7 ν c2 := by rw [B7_eval, B7_eval]; ring
    have hsgn_pos : ∀ (x a : ℝ), 0 < a → Real.sign (x * a) = Real.sign x := fun x a ha ↦ by
      rcases lt_trichotomy x 0 with h | h | h
      · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h ha), Real.sign_of_neg h]
      · rw [h, zero_mul, Real.sign_zero]
      · rw [Real.sign_of_pos (mul_pos h ha), Real.sign_of_pos h]
    have hs1 : Real.sign (IndefiniteTheta.bilinForm A7 c1 ν / Real.sqrt (-IndefiniteTheta.quadForm A7 c1) *
        Real.sqrt τ.im) = Real.sign (B7 c1 ν) := by
      change Real.sign (B7 c1 ν / Real.sqrt (-Q7 c1) * Real.sqrt τ.im) = Real.sign (B7 c1 ν)
      rw [div_eq_mul_inv, mul_assoc]
      exact hsgn_pos (B7 c1 ν) ((Real.sqrt (-Q7 c1))⁻¹ * Real.sqrt τ.im) (by positivity)
    have hs2 : Real.sign (IndefiniteTheta.bilinForm A7 c2 ν / Real.sqrt (-IndefiniteTheta.quadForm A7 c2) *
        Real.sqrt τ.im) = Real.sign (B7 c2 ν) := by
      change Real.sign (B7 c2 ν / Real.sqrt (-Q7 c2) * Real.sqrt τ.im) = Real.sign (B7 c2 ν)
      rw [div_eq_mul_inv, mul_assoc]
      exact hsgn_pos (B7 c2 ν) ((Real.sqrt (-Q7 c2))⁻¹ * Real.sqrt τ.im) (by positivity)
    have hsq1 : (IndefiniteTheta.bilinForm A7 c1 ν / Real.sqrt (-IndefiniteTheta.quadForm A7 c1) *
        Real.sqrt τ.im) ^ 2 = -(B7 c1 ν ^ 2 / Q7 c1) * τ.im := by
      change (B7 c1 ν / Real.sqrt (-Q7 c1) * Real.sqrt τ.im) ^ 2 = -(B7 c1 ν ^ 2 / Q7 c1) * τ.im
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hτ.le]
      field_simp [hQc1.ne]
    have hsq2 : (IndefiniteTheta.bilinForm A7 c2 ν / Real.sqrt (-IndefiniteTheta.quadForm A7 c2) *
        Real.sqrt τ.im) ^ 2 = -(B7 c2 ν ^ 2 / Q7 c2) * τ.im := by
      change (B7 c2 ν / Real.sqrt (-Q7 c2) * Real.sqrt τ.im) ^ 2 = -(B7 c2 ν ^ 2 / Q7 c2) * τ.im
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hτ.le]
      field_simp [hQc2.ne]
    rw [hs1, hs2, hsq1, hsq2, hsym1, hsym2]
    push_cast; ring
  have h1 := summable_signpart k j hτ
  have h2 := summable_betaSum_c1 k j hτ
  have h3 := summable_betaSum_c2 k j hτ
  unfold vth7 IndefiniteTheta.indefTheta
  change (∑' n : Fin 2 → ℤ,
      let ν : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
      IndefiniteTheta.indefWeight A7 c1 c2 ν τ *
        cexp (2 * π * I * (Q7 ν : ℂ) * τ + 2 * π * I * (B7 ν (aVec j) : ℂ))) = _
  rw [tsum_congr hterm, (h1.sub h2).tsum_add h3, h1.tsum_sub h2]
  change _ - betaSumSigma c1 k j τ + betaSumSigma c2 k j τ = _
  rw [sigma_swap.2.2.2 k j hτ]
  ring

/-- **Theorem 5.6.5** (`p4:thm:completion`, eqs. `p4:eq:comp0`–`p4:eq:comp1`).
For `τ ∈ ℍ` and `q = e^{2πiτ}`, the three completion identities expressing
`(ζ₁₄⁻¹ / (2 η(τ))) ϑ[k, j](τ)` as `q^c ℱ_i(q)` plus two `R_{a, b}(21τ)` terms. -/
theorem vth7_completion {τ : ℂ} (hτ : 0 < τ.im) :
    let q : ℂ := cexp (2 * π * I * τ)
    (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) * vth7 1 1 τ =
      cexp (2 * π * I * (-1 / 168 : ℂ) * τ) * F0 q +
        zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * τ) +
        zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * τ) ∧
    (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) * vth7 3 5 τ =
      cexp (2 * π * I * (47 / 168 : ℂ) * τ) * F2 q +
        zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * τ) +
        zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * τ) ∧
    (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) * vth7 5 3 τ =
      cexp (2 * π * I * (-25 / 168 : ℂ) * τ) * F1 q +
        zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * τ) +
        zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * τ) := by
  intro q
  obtain ⟨hs0, hs2, hs1⟩ := vth7_signpart hτ
  obtain ⟨hb0, hb2, hb1⟩ := betaSum_c1 hτ
  have heta_ne : LerchSums.eta τ ≠ 0 := LerchSums.eta_ne_zero τ hτ
  have hzeta14_ne : zeta 14 ≠ 0 := Complex.exp_ne_zero _
  have hzeta_mul_inv : zeta 14 ^ (-1 : ℤ) * zeta 14 = 1 := by
    rw [_root_.zpow_neg_one, inv_mul_cancel₀ hzeta14_ne]
  have hzeta_eq : ∀ (N : ℕ) (a : ℤ),
      zeta N ^ a = cexp (2 * π * I * (a : ℂ) / (N : ℂ)) := by
    intro N a; unfold zeta; rw [← Complex.exp_int_mul]; congr 1; ring
  have hzeta_prod : ∀ (N1 N2 N3 : ℕ) (a1 a2 a3 : ℤ),
      ((a1 : ℂ) / (N1 : ℂ) + (a2 : ℂ) / (N2 : ℂ) = (a3 : ℂ) / (N3 : ℂ)) →
      zeta N1 ^ a1 * zeta N2 ^ a2 = zeta N3 ^ a3 := by
    intro N1 N2 N3 a1 a2 a3 h
    rw [hzeta_eq, hzeta_eq, hzeta_eq, ← Complex.exp_add]
    congr 1
    linear_combination (2 * π * I) * h
  have hlin : ∀ (A B1 R1 B2 R2 : ℂ),
      (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) *
          (2 * LerchSums.eta τ * zeta 14 * A - 2 * (-LerchSums.eta τ * (B1 * R1 + B2 * R2))) =
        A + (zeta 14 ^ (-1 : ℤ) * B1) * R1 + (zeta 14 ^ (-1 : ℤ) * B2) * R2 := by
    intro A B1 R1 B2 R2
    have h2eta : (2 : ℂ) * LerchSums.eta τ ≠ 0 := mul_ne_zero (by norm_num) heta_ne
    have hfac :
        2 * LerchSums.eta τ * zeta 14 * A - 2 * (-LerchSums.eta τ * (B1 * R1 + B2 * R2)) =
          (2 * LerchSums.eta τ) * (zeta 14 * A + B1 * R1 + B2 * R2) := by ring
    rw [hfac, ← mul_assoc, div_mul_cancel₀ _ h2eta]
    linear_combination A * hzeta_mul_inv
  refine ⟨?_, ?_, ?_⟩
  · -- Case (1, 1)
    rw [vth7_decomp 1 1 hτ, hs0, hb0]
    have h1 : zeta 14 ^ (-1 : ℤ) * zeta 12 ^ (-1 : ℤ) = zeta 84 ^ (-13 : ℤ) :=
      hzeta_prod 14 12 84 (-1) (-1) (-13) (by norm_num)
    have h2 : zeta 14 ^ (-1 : ℤ) * zeta 12 = zeta 84 := by
      simpa only [zpow_one] using hzeta_prod 14 12 84 (-1) 1 1 (by norm_num)
    rw [show 2 * LerchSums.eta τ * zeta 14 * cexp (2 * π * I * (-1 / 168 : ℂ) * τ) * F0 q =
        2 * LerchSums.eta τ * zeta 14 * (cexp (2 * π * I * (-1 / 168 : ℂ) * τ) * F0 q) by ring]
    rw [hlin, h1, h2]
  · -- Case (3, 5)
    rw [vth7_decomp 3 5 hτ, hs2, hb2]
    have h1 : zeta 14 ^ (-1 : ℤ) * zeta 12 ^ (5 : ℤ) = zeta 84 ^ (29 : ℤ) :=
      hzeta_prod 14 12 84 (-1) 5 29 (by norm_num)
    have h2 : zeta 14 ^ (-1 : ℤ) * zeta 12 ^ (-5 : ℤ) = zeta 84 ^ (-41 : ℤ) :=
      hzeta_prod 14 12 84 (-1) (-5) (-41) (by norm_num)
    rw [show 2 * LerchSums.eta τ * zeta 14 * cexp (2 * π * I * (47 / 168 : ℂ) * τ) * F2 q =
        2 * LerchSums.eta τ * zeta 14 * (cexp (2 * π * I * (47 / 168 : ℂ) * τ) * F2 q) by ring]
    rw [hlin, h1, h2]
  · -- Case (5, 3)
    rw [vth7_decomp 5 3 hτ, hs1, hb1]
    have h1 : zeta 14 ^ (-1 : ℤ) * zeta 4 = zeta 28 ^ (5 : ℤ) := by
      simpa only [zpow_one] using hzeta_prod 14 4 28 (-1) 1 5 (by norm_num)
    have h2 : zeta 14 ^ (-1 : ℤ) * zeta 4 ^ (-1 : ℤ) = zeta 28 ^ (-9 : ℤ) :=
      hzeta_prod 14 4 28 (-1) (-1) (-9) (by norm_num)
    rw [show 2 * LerchSums.eta τ * zeta 14 * cexp (2 * π * I * (-25 / 168 : ℂ) * τ) * F1 q =
        2 * LerchSums.eta τ * zeta 14 * (cexp (2 * π * I * (-25 / 168 : ℂ) * τ) * F1 q) by ring]
    rw [hlin, h1, h2]

end MockTheta.SeventhOrder
