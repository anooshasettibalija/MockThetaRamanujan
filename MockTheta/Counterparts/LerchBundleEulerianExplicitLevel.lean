import MockTheta.Counterparts.WellDefinedAndFormal
import MockTheta.SeventeenFunctions.FullClauses

/-!
# Lerch sum bundle, Eulerian power series, single-cutter (R2), explicit levels

Counterparts for Chapters 2, 3 and 7 of the TeX.

Declarations for rows `2.4.4`, `7.3.6`/`7.2.1`, `7.2.5` and `7.9.7`: the complete Proposition 1.4 of Zwegers for `μ`, the Eulerian series of the twenty
functions as formal power series, the passage from single-cutter (R2) to finite-sum (R2), and
explicit-level (R2) universal in `σ` and `N₀`.

## Main declarations
1. **Row `2.4.4` (TeX l. `2714–2745`, esp. l. `2726–2735`):**
   `MockTheta.Extras.Guarded2.lerchMu_prop14_complete` bundles all 8 parts of Zwegers
   Proposition 1.4 together with `lerchMuWellDefined` witnesses and all four part-(6) clauses
   omitted from `lerchMu_prop14_guarded` (simple poles with nonzero residues at every lattice
   point, residue limit at `0`, joint continuity on `(ℂ \ Λ)²`, and holomorphy along every
   diagonal complex line `z ↦ (u₀ + z, v₀ + z)`).
2. **Row `7.3.6` (TeX l. `16347`; row `7.2.1`, TeX l. `16109`):**
   `MockTheta.SeventeenFunctions.twentyEulerianData_fps_hasSum` together with
   `twentyEulerianData_isEulerianFPS` is the statement of row 7.3.6 in `ℂ[[q]]`, with uniqueness
   `twentyEulerianData_fps_unique`; the `SeventeenFn` versions are
   `seventeenEulerianData_fps_hasSum`, `seventeenEulerianData_isEulerianFPS`,
   `seventeenEulerianData_fps_unique`. `…_isEulerianFPS` alone holds for every `EulerianTerm` by
   definition and says nothing about the series `M`.
3. **Row `7.2.5` (TeX l. `16162–16184`):**
   `MockTheta.ThirdOrder.weaklyHolomorphicCutter_to_weaklyHolomorphicForm`, and
   `MockTheta.ThirdOrder.R2_single_implies_R2FiniteSumsUHP`, the implication "(R2) of Definition 7.2.5
   implies finite-sum (R2)"; `MockTheta.ThirdOrder.ramanujanConditions_R2_implies_R2FiniteSumsUHP` is
   its corollary for functions satisfying all three conditions.
4. **Row `7.9.7` (TeX l. `18574–18590`):**
   `MockTheta.SeventeenFunctions.R2_explicit_level_of_principalPart`,
   `MockTheta.SeventeenFunctions.R2_explicit_level_forall`,
   `MockTheta.SeventeenFunctions.R2_dilated_twenty_explicit_level_of_principalPart`, and
   `MockTheta.SeventeenFunctions.R2_dilated_twenty_explicit_level_forall`, with `σ` and `N₀` universally
   quantified (matching TeX Theorem `p6:thm:R2`).

## Numbered statements
None; this file adds counterparts of rows declared elsewhere. No existing declaration is modified.
-/

open Complex Real Filter Topology Set
open scoped MatrixGroups UpperHalfPlane

/-! ============================================================================
    SECTION 1 — Row 2.4.4 (TeX l. 2714–2745):
    Complete 8-part Zwegers Proposition 1.4 bundle for `lerchMu`
    ============================================================================ -/

namespace MockTheta.Extras.Guarded2

open MockTheta.LerchSums (lattice jacobiTheta lerchMu
  lerchMu_simple_pole lerchMu_residue_zero lerchMu_continuousOn lerchMu_differentiableOn_diag)

/-- **Complete guarded bundle of Zwegers Proposition 1.4** (Row `2.4.4`, TeX l. `2714–2745`): bundles `lerchMuWellDefined` pole-free convergence certificates together with
all 8 parts of Proposition 1.4, including all clauses of part (6):
- meromorphy of `u ↦ μ(u, v; τ)` on `ℂ`, holomorphy on `ℂ \ Λ`, and a simple pole with nonzero
  residue at every `n τ + m ∈ Λ` (simple poles exactly at the lattice `Λ`);
- residue limit `lim_{u → 0} u μ(u, v; τ) = (-1 / (2 π i)) / ϑ(v; τ)`;
- joint continuity of `(u, v) ↦ μ(u, v; τ)` on `(ℂ \ Λ)²`;
- holomorphy of `v ↦ μ(u, v; τ)` on `ℂ \ Λ`;
- holomorphy along every complex diagonal line `z ↦ (u₀ + z, v₀ + z)` while it stays in
  `(ℂ \ Λ)²`. -/
theorem lerchMu_prop14_complete {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined u v τ ∧
    (lerchMuWellDefined (u + 1) v τ ∧ lerchMu (u + 1) v τ = -lerchMu u v τ) ∧
    (lerchMuWellDefined u (v + 1) τ ∧ lerchMu u (v + 1) τ = -lerchMu u v τ) ∧
    (lerchMuWellDefined (u + τ) v τ ∧
      lerchMu u v τ + cexp (-2 * π * I * (u - v) - π * I * τ) * lerchMu (u + τ) v τ =
        -I * cexp (-π * I * (u - v) - π * I * τ / 4)) ∧
    (lerchMuWellDefined (u + τ) (v + τ) τ ∧ lerchMu (u + τ) (v + τ) τ = lerchMu u v τ) ∧
    (lerchMuWellDefined (-u) (-v) τ ∧ lerchMu (-u) (-v) τ = lerchMu u v τ) ∧
    (MeromorphicOn (fun w ↦ lerchMu w v τ) Set.univ ∧
      DifferentiableOn ℂ (fun w ↦ lerchMu w v τ) (lattice τ)ᶜ ∧
      (∀ n m : ℤ, ∃ c : ℂ, c ≠ 0 ∧
        Tendsto (fun w ↦ (w - (n * τ + m)) * lerchMu w v τ) (𝓝[≠] (n * τ + m)) (𝓝 c)) ∧
      Tendsto (fun w ↦ w * lerchMu w v τ) (𝓝[≠] 0) (𝓝 (-1 / (2 * π * I) / jacobiTheta v τ)) ∧
      ContinuousOn (fun p : ℂ × ℂ ↦ lerchMu p.1 p.2 τ) ((lattice τ)ᶜ ×ˢ (lattice τ)ᶜ) ∧
      DifferentiableOn ℂ (fun w ↦ lerchMu u w τ) (lattice τ)ᶜ ∧
      (∀ u₀ v₀ : ℂ, DifferentiableOn ℂ (fun z ↦ lerchMu (u₀ + z) (v₀ + z) τ)
        {z | u₀ + z ∉ lattice τ ∧ v₀ + z ∉ lattice τ})) ∧
    (∀ z : ℂ, u + z ∉ lattice τ → v + z ∉ lattice τ →
      lerchMuWellDefined (u + z) (v + z) τ ∧
      lerchMu (u + z) (v + z) τ - lerchMu u v τ =
        1 / (2 * π * I) *
          (deriv (fun w ↦ jacobiTheta w τ) 0 * jacobiTheta (u + v + z) τ * jacobiTheta z τ /
            (jacobiTheta u τ * jacobiTheta v τ * jacobiTheta (u + z) τ *
              jacobiTheta (v + z) τ))) ∧
    (lerchMuWellDefined v u τ ∧ lerchMu v u τ = lerchMu u v τ) := by
  obtain ⟨hwd, h1, h2, h3, h4, h5, ⟨h6mero, h6u, h6v⟩, h7, h8⟩ :=
    lerchMu_prop14_guarded hτ hu hv
  exact ⟨hwd, h1, h2, h3, h4, h5,
    ⟨h6mero, h6u,
     fun n m ↦ lerchMu_simple_pole hτ hv n m,
     lerchMu_residue_zero hτ hv,
     lerchMu_continuousOn hτ,
     h6v,
     fun u₀ v₀ ↦ lerchMu_differentiableOn_diag hτ u₀ v₀⟩,
    h7, h8⟩

end MockTheta.Extras.Guarded2

/-! ============================================================================
    SECTION 2 — Row 7.3.6 (TeX l. 16347; row 7.2.1, TeX l. 16109):
    `IsEulerianFPS` and power-series uniqueness for all 20 (and 17) mock theta series
    ============================================================================ -/

namespace MockTheta.SeventeenFunctions

/-- Elementary uniqueness of formal power series representing the same function on `‖q‖ < 1`:
if `∑_{k ≥ 0} F_k q^k = ∑_{k ≥ 0} G_k q^k` for all `‖q‖ < 1`, then `F = G` in `ℂ[[q]]`. -/
private lemma powerSeries_eq_of_hasSum_disc {F G : PowerSeries ℂ} {f : ℂ → ℂ}
    (hF : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ (PowerSeries.coeff k F) * q ^ k) (f q))
    (hG : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ (PowerSeries.coeff k G) * q ^ k) (f q)) :
    F = G := by
  let c : ℕ → ℂ := fun k ↦ PowerSeries.coeff k F - PowerSeries.coeff k G
  have hc_hasSum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ c k * q ^ k) 0 := by
    intro q hq
    have hsub := (hF q hq).sub (hG q hq)
    rw [sub_self] at hsub
    exact hsub.congr_fun fun k ↦ by dsimp only [c]; ring
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hhalf_tend : Tendsto (fun k : ℕ ↦ c k * (1 / 2 : ℂ) ^ k) atTop (𝓝 0) :=
    (hc_hasSum (1 / 2 : ℂ) hhalf_norm).summable.tendsto_atTop_zero
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_nhds.mp hhalf_tend.norm)
    (Metric.ball 0 1) (by simp) Metric.isOpen_ball
  let B : ℝ := max 1 (Finset.sup' (Finset.range (N₀ + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦ ‖c k * (1 / 2 : ℂ) ^ k‖)
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  have hB_half : ∀ k : ℕ, ‖c k * (1 / 2 : ℂ) ^ k‖ ≤ B := by
    intro k
    by_cases hk : k < N₀ + 1
    · exact le_trans (Finset.le_sup' (fun j ↦ ‖c j * (1 / 2 : ℂ) ^ j‖)
        (Finset.mem_range.mpr hk)) (le_max_right _ _)
    · have hlt : ‖c k * (1 / 2 : ℂ) ^ k‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hN₀ k (by omega)
      exact le_trans hlt.le (le_max_left _ _)
  have hB_coeff : ∀ k : ℕ, ‖c k‖ ≤ B * (2 : ℝ) ^ k := by
    intro k
    have h1 := hB_half k
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num, inv_pow] at h1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc ‖c k‖ = ‖c k‖ * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := by field_simp [h2pos.ne']
      _ ≤ B * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 h2pos.le
  have hc_zero : ∀ n : ℕ, c n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hbound : ∀ r : ℝ, 0 < r → r < 1 / 4 → ‖c n‖ ≤ B * (2 : ℝ) ^ (n + 2) * r := by
        intro r hr0 hr4
        have hr_norm : ‖(r : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith
        have hsum_r := hc_hasSum (r : ℂ) hr_norm
        have hsplit := hsum_r.summable.sum_add_tsum_nat_add (n + 1)
        rw [hsum_r.tsum_eq] at hsplit
        have hfin : ∑ k ∈ Finset.range (n + 1), c k * (r : ℂ) ^ k = c n * (r : ℂ) ^ n := by
          rw [Finset.sum_range_succ]
          have hprev : ∑ k ∈ Finset.range n, c k * (r : ℂ) ^ k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
          rw [hprev, zero_add]
        rw [hfin] at hsplit
        have hcn_eq : c n * (r : ℂ) ^ n =
            -(∑' m : ℕ, c (m + (n + 1)) * (r : ℂ) ^ (m + (n + 1))) := by
          linear_combination hsplit
        have h2r_lt : 2 * r < 1 / 2 := by linarith
        have hgeom : Summable (fun m : ℕ ↦ (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * (2 * r) ^ m) :=
          (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
        have hterm_le : ∀ m : ℕ,
            ‖c (m + (n + 1)) * (r : ℂ) ^ (m + (n + 1))‖ ≤
              (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * (2 * r) ^ m := by
          intro m
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          calc ‖c (m + (n + 1))‖ * r ^ (m + (n + 1))
              ≤ (B * (2 : ℝ) ^ (m + (n + 1))) * r ^ (m + (n + 1)) :=
                mul_le_mul_of_nonneg_right (hB_coeff (m + (n + 1))) (by positivity)
            _ = (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * (2 * r) ^ m := by
                rw [pow_add, pow_add, mul_pow]; ring
        have hnorm_summable :
            Summable (fun m : ℕ ↦ ‖c (m + (n + 1)) * (r : ℂ) ^ (m + (n + 1))‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
        have hnorm_le : ‖c n‖ * r ^ n ≤
            (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * (1 - 2 * r)⁻¹ := by
          have hlhs : ‖c n‖ * r ^ n = ‖c n * (r : ℂ) ^ n‖ := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          rw [hlhs, hcn_eq, norm_neg]
          calc ‖∑' m : ℕ, c (m + (n + 1)) * (r : ℂ) ^ (m + (n + 1))‖
              ≤ ∑' m : ℕ, ‖c (m + (n + 1)) * (r : ℂ) ^ (m + (n + 1))‖ :=
                norm_tsum_le_tsum_norm hnorm_summable
            _ ≤ ∑' m : ℕ, (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * (2 * r) ^ m :=
                hnorm_summable.tsum_le_tsum hterm_le hgeom
            _ = (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * (1 - 2 * r)⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
        have hinv_le : (1 - 2 * r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        have hrn_pos : (0 : ℝ) < r ^ n := pow_pos hr0 n
        have hmul_le : ‖c n‖ * r ^ n ≤ (B * (2 : ℝ) ^ (n + 2) * r) * r ^ n := by
          calc ‖c n‖ * r ^ n
              ≤ (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * (1 - 2 * r)⁻¹ := hnorm_le
            _ ≤ (B * (2 : ℝ) ^ (n + 1) * r ^ (n + 1)) * 2 :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = (B * (2 : ℝ) ^ (n + 2) * r) * r ^ n := by
                rw [pow_succ, pow_succ]; ring
        exact le_of_mul_le_mul_right hmul_le hrn_pos
      by_contra hne
      have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
      let K : ℝ := B * (2 : ℝ) ^ (n + 2) + 1
      have hK_pos : 0 < K := by positivity
      let r : ℝ := min (1 / 8) (‖c n‖ / (2 * K))
      have hr0 : 0 < r := lt_min (by norm_num) (div_pos hpos (by positivity))
      have hr4 : r < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h1 := hbound r hr0 hr4
      have hr_le : r ≤ ‖c n‖ / (2 * K) := min_le_right _ _
      have h2 : B * (2 : ℝ) ^ (n + 2) * r < K * r := by nlinarith
      have h3 : K * r ≤ ‖c n‖ / 2 := by
        calc K * r ≤ K * (‖c n‖ / (2 * K)) := mul_le_mul_of_nonneg_left hr_le hK_pos.le
          _ = ‖c n‖ / 2 := by field_simp [hK_pos.ne']
      linarith
  ext n
  exact sub_eq_zero.mp (hc_zero n)

/-- **Row 7.3.6 (`p6:lem:eulerall`) in `ℂ[[q]]`, Eulerian part**: for
every one of the twenty mock theta functions `M : TwentyFn`, the formal power series
`eulerianTermToFPS (twentyEulerianData M) ∈ ℂ[[q]]` satisfies `IsEulerianFPS` (as a single
Eulerian term). This alone holds for every `EulerianTerm` by definition and says nothing about the
series `M`: the statement of row 7.3.6 is `twentyEulerianData_fps_hasSum` together with this
theorem, with uniqueness `twentyEulerianData_fps_unique`. -/
theorem twentyEulerianData_isEulerianFPS (M : TwentyFn) :
    MockTheta.Extras.Guarded2.IsEulerianFPS
      (MockTheta.Extras.Guarded2.eulerianTermToFPS (twentyEulerianData M)) :=
  ⟨[twentyEulerianData M], by simp⟩

/-- **Row 7.3.6 (`p6:lem:eulerall`), analytic-to-FPS identification**:
for every `M : TwentyFn` and every `q : ℂ` with `‖q‖ < 1`, the formal power series
`eulerianTermToFPS (twentyEulerianData M) ∈ ℂ[[q]]` converges to `M.series q`. -/
theorem twentyEulerianData_fps_hasSum (M : TwentyFn) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        (PowerSeries.coeff k (MockTheta.Extras.Guarded2.eulerianTermToFPS (twentyEulerianData M))) *
          q ^ k)
      (M.series q) := by
  rw [twentyEulerianData_eval M q hq]
  exact MockTheta.Extras.Guarded2.eulerianTerm_toFPS_hasSum (twentyEulerianData M) hq

/-- **Row 7.3.6 (`p6:lem:eulerall`), uniqueness in `ℂ[[q]]`**: any formal
power series `F ∈ ℂ[[q]]` whose power series converges to `M.series q` on `‖q‖ < 1` equals
`eulerianTermToFPS (twentyEulerianData M)` and satisfies `IsEulerianFPS F`. -/
theorem twentyEulerianData_fps_unique (M : TwentyFn) (F : PowerSeries ℂ)
    (hF : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ (PowerSeries.coeff k F) * q ^ k) (M.series q)) :
    F = MockTheta.Extras.Guarded2.eulerianTermToFPS (twentyEulerianData M) ∧
    MockTheta.Extras.Guarded2.IsEulerianFPS F := by
  have heq : F = MockTheta.Extras.Guarded2.eulerianTermToFPS (twentyEulerianData M) :=
    powerSeries_eq_of_hasSum_disc hF (fun q hq ↦ twentyEulerianData_fps_hasSum M hq)
  exact ⟨heq, heq ▸ twentyEulerianData_isEulerianFPS M⟩

/-- **`IsEulerianFPS` for all 17 of Ramanujan's mock theta functions**.
This alone holds for every `EulerianTerm` by definition and says nothing about the series `M`: the
statement of row 7.3.6 for the seventeen is `seventeenEulerianData_fps_hasSum` together with this
theorem, with uniqueness `seventeenEulerianData_fps_unique`. -/
theorem seventeenEulerianData_isEulerianFPS (M : SeventeenFn) :
    MockTheta.Extras.Guarded2.IsEulerianFPS
      (MockTheta.Extras.Guarded2.eulerianTermToFPS (twentyEulerianData (TwentyFn.ofSeventeen M))) :=
  twentyEulerianData_isEulerianFPS (TwentyFn.ofSeventeen M)

/-- **Power-series convergence to `M.series q` for all 17 of Ramanujan's functions**. -/
theorem seventeenEulerianData_fps_hasSum (M : SeventeenFn) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        (PowerSeries.coeff k
          (MockTheta.Extras.Guarded2.eulerianTermToFPS
            (twentyEulerianData (TwentyFn.ofSeventeen M)))) * q ^ k)
      (M.series q) := by
  rw [← TwentyFn.series_ofSeventeen M hq]
  exact twentyEulerianData_fps_hasSum (TwentyFn.ofSeventeen M) hq

/-- **Uniqueness in `ℂ[[q]]` for all 17 of Ramanujan's functions**: any formal
power series `F ∈ ℂ[[q]]` converging to `M.series q` on `‖q‖ < 1` equals
`eulerianTermToFPS (twentyEulerianData (TwentyFn.ofSeventeen M))` and satisfies
`IsEulerianFPS F`. -/
theorem seventeenEulerianData_fps_unique (M : SeventeenFn) (F : PowerSeries ℂ)
    (hF : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ (PowerSeries.coeff k F) * q ^ k) (M.series q)) :
    F = MockTheta.Extras.Guarded2.eulerianTermToFPS
          (twentyEulerianData (TwentyFn.ofSeventeen M)) ∧
    MockTheta.Extras.Guarded2.IsEulerianFPS F := by
  have heq : F = MockTheta.Extras.Guarded2.eulerianTermToFPS
      (twentyEulerianData (TwentyFn.ofSeventeen M)) :=
    powerSeries_eq_of_hasSum_disc hF (fun q hq ↦ seventeenEulerianData_fps_hasSum M hq)
  exact ⟨heq, heq ▸ seventeenEulerianData_isEulerianFPS M⟩

end MockTheta.SeventeenFunctions

/-! ============================================================================
    SECTION 3 — Row 7.2.5 (TeX l. 16162–16184):
    Public conversion `WeaklyHolomorphicCutter → HarmonicMaass.WeaklyHolomorphicForm`
    and `RamanujanConditions.R2 → R2FiniteSumsUHP`
    ============================================================================ -/

namespace MockTheta.ThirdOrder

open MockTheta.FifthOrderVector.Theta (ee)
open private weaklyHolomorphicCutter_to_part8 from MockTheta.SeventeenFunctions.R2Cutter

/-- **Public conversion from `SeventeenFunctions.WeaklyHolomorphicCutter` to `HarmonicMaass.WeaklyHolomorphicForm`**
(Row `7.2.5`, TeX l. `16162–16184`): every weakly holomorphic cutter of
half-integer weight `k₂ / 2` on some `Γ(N')` (`4 ∣ N'`) extends by `0` outside `ℍ` to a
`HarmonicMaass.WeaklyHolomorphicForm` of real weight `k₂ / 2` on a finite-index subgroup with unitary
multiplier. -/
theorem weaklyHolomorphicCutter_to_weaklyHolomorphicForm {k2 : ℤ} {g : ℍ → ℂ}
    (hg : SeventeenFunctions.WeaklyHolomorphicCutter k2 g) :
    ∃ (Γ' : Subgroup SL(2, ℤ)) (vg : SL(2, ℤ) → ℂ),
      HarmonicMaass.WeaklyHolomorphicForm ((k2 : ℝ) / 2) Γ' vg
        (fun τ : ℂ ↦ if h : 0 < τ.im then g ⟨τ, h⟩ else 0) :=
  weaklyHolomorphicCutter_to_part8 hg

/-- General single-cutter `(R2)` implies finite-sum `(R2)` on `ℍ` (`R2FiniteSumsUHP`) for any
function `H : ℍ → ℂ`. This is the implication "(R2) of Definition 7.2.5
implies finite-sum (R2)" (row 7.2.5). -/
theorem R2_single_implies_R2FiniteSumsUHP {H : ℍ → ℂ}
    (hR2 : ∀ r : ℚ, 0 ≤ r → r < 1 →
      ∃ (k2 : ℤ) (θζ : ℍ → ℂ) (L : ℂ),
        SeventeenFunctions.WeaklyHolomorphicCutter k2 θζ ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          H (SeventeenFunctions.radialTau r ht) - θζ (SeventeenFunctions.radialTau r ht) else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    R2FiniteSumsUHP H := by
  intro r hr0 hr1
  obtain ⟨k2, θζ, L, hcut, hlim⟩ := hR2 r hr0 hr1
  obtain ⟨Γ', vg, hwhf⟩ := weaklyHolomorphicCutter_to_weaklyHolomorphicForm hcut
  refine ⟨1, fun _ ↦ (k2 : ℝ) / 2, fun _ ↦ Γ', fun _ ↦ vg,
    fun _ τ ↦ if h : 0 < τ.im then θζ ⟨τ, h⟩ else 0, fun _ ↦ 0, L,
    fun _ ↦ hwhf, ?_⟩
  refine hlim.congr fun t ↦ ?_
  by_cases ht : 0 < t
  · rw [dite_eq_left ht, dite_eq_left ht]
    simp only [Fin.sum_univ_one, Rat.cast_zero, zero_mul, show ee (0 : ℂ) = 1 by simp [ee],
      one_mul]
    have him : 0 < ((SeventeenFunctions.radialTau r ht : ℍ) : ℂ).im := (SeventeenFunctions.radialTau r ht).im_pos
    rw [dite_eq_left him]
  · rw [dite_eq_right ht, dite_eq_right ht]

/-- **Row 7.2.5 (`p6:def:R123`), corollary of `R2_single_implies_R2FiniteSumsUHP`**: for ANY `M : ℂ → ℂ`, `γ : ℚ`, `δ : ℕ`, `cM : ℂ` satisfying all three
conditions `SeventeenFunctions.RamanujanConditions M γ δ cM`,
`ThirdOrder.R2FiniteSumsUHP (SeventeenFunctions.normalisedH M γ δ cM)` holds. The hypothesis is the whole structure
((R1), (R2), (R3)), of which only `.R2` is used; for a function with (R2) alone use
`R2_single_implies_R2FiniteSumsUHP`, which is the implication "(R2) of Definition 7.2.5 implies
finite-sum (R2)". -/
theorem ramanujanConditions_R2_implies_R2FiniteSumsUHP
    {M : ℂ → ℂ} {γ : ℚ} {δ : ℕ} {cM : ℂ}
    (hRC : SeventeenFunctions.RamanujanConditions M γ δ cM) :
    R2FiniteSumsUHP (SeventeenFunctions.normalisedH M γ δ cM) :=
  R2_single_implies_R2FiniteSumsUHP hRC.R2

end MockTheta.ThirdOrder

/-! ============================================================================
    SECTION 4 — Row 7.9.7 (TeX l. 18574–18590):
    `R2_explicit_level` and `R2_dilated_twenty_explicit_level` with `σ` and `N₀`
    universally quantified
    ============================================================================ -/

namespace MockTheta.SeventeenFunctions

open MockTheta.LerchSums (sqrtBranch)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP thetaZero)
open MockTheta.SeventeenFunctions.R2 (jN)

/-- Filtering a finite principal part `(E, C)` to its nonzero support `E.filter (fun ν ↦ C ν ≠ 0)`
preserves `HasFinitePrincipalPartAt`. -/
private lemma hasFinitePrincipalPartAt_filter_ne_zero {u : ℍ → ℂ} {σ : SL(2, ℤ)}
    {E : Finset ℚ} {C : ℚ → ℂ} (hpp : HasFinitePrincipalPartAt u σ E C) :
    HasFinitePrincipalPartAt u σ (E.filter fun ν ↦ C ν ≠ 0) C := by
  obtain ⟨hE, ε, y₀, K, hε, hy₀, hK, hbd⟩ := hpp
  refine ⟨fun ν hν ↦ hE ν (Finset.mem_filter.mp hν).1, ε, y₀, K, hε, hy₀, hK, fun w hw ↦ ?_⟩
  have hsum_eq :
      ∑ ν ∈ E.filter (fun ν ↦ C ν ≠ 0), C ν * ee ((ν : ℂ) * (w : ℂ)) =
        ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hC : C ν = 0
    · simp [hC]
    · simp [hC]
  rw [hsum_eq]
  exact hbd w hw

/-- **Row 7.9.7 (a)–(c) (`p6:thm:R2`), fully universal in `σ`, `(E, C)`, and `N₀`**: given ANY `M : TwentyFn`, ANY `r : ℚ`, ANY `σ ∈ SL(2, ℤ)` with `σ 1 0 = k > 0` and
`(σ 0 0 : ℚ) / k = r` (so `σ(i∞) = r`), ANY finite principal part `(E, C)` of `ĥ_M` at `σ`, and
ANY `N₀ > 0` with `4 ∣ N₀` and `N₀ · E ⊆ ℤ`, produces `p : Polynomial ℂ` such that
`θ_ζ(τ) = θ(τ) p(j(k² N₀ τ))` satisfies holomorphy on `ℍ`, `Γ₀(k² N₀)` modularity with multiplier
`ν_θ`, `WeaklyHolomorphicCutterAt 1 (k² N₀) θ_ζ`, `WeaklyHolomorphicCutter 1 θ_ζ`, the exponential
error bound `O(e^{-2π Im w / N₀})` at `σ`, and all three radial limits `-L_ζ`,
`-L_ζ + c_M e(γ r)`, and `e(-γ r)(-L_ζ) + c_M`. -/
theorem R2_explicit_level_of_principalPart (M : TwentyFn) (r : ℚ)
    (σ : SL(2, ℤ)) {k : ℕ} (hk : 0 < k) (hk1 : σ 1 0 = (k : ℤ))
    (hσr : (σ 0 0 : ℚ) / (k : ℚ) = r)
    (E : Finset ℚ) (C : ℚ → ℂ) (hpp : HasFinitePrincipalPartAt (completion M) σ E C)
    (N0 : ℕ) (hN0_pos : 0 < N0) (hN0_4 : 4 ∣ N0)
    (hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) :
    ∃ Lζ : ℂ,
      Tendsto (fun t : ℝ ↦ nonholPart M ((r : ℂ) + (t : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      Tendsto (fun t : ℝ ↦ periodStar (shadowFn M) ((r : ℂ) + (t : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
      ∃ p : Polynomial ℂ,
        let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
        DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then θζ ⟨z, hz⟩ else 0)
          {z : ℂ | 0 < z.im} ∧
        (∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
          θζ (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
        WeaklyHolomorphicCutterAt 1 (k ^ 2 * N0) θζ ∧
        WeaklyHolomorphicCutter 1 θζ ∧
        (∃ K : ℝ, 0 < K ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
          ‖slashHalf θζ σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
            K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ))) ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
            θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Lζ)) ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series M.gammaExp 1 0 (radialTau r ht) -
            θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ))
          (𝓝 (-Lζ + M.constShift * ee ((M.gammaExp : ℂ) * (r : ℂ)))) ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          M.series (ee (radialTau r ht : ℂ)) -
            ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * θζ (radialTau r ht) else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (ee (-(M.gammaExp : ℂ) * (r : ℂ)) * (-Lζ) + M.constShift)) := by
  obtain ⟨Lζ, hLζ⟩ := (nonholPart_radial_limit M r one_pos).1
  have hLζ' : Tendsto (fun t : ℝ ↦ nonholPart M ((r : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 Lζ) := by simpa using hLζ
  have hper' : Tendsto (fun t : ℝ ↦ periodStar (shadowFn M) ((r : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 Lζ) := by
    refine hLζ'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have him : 0 < ((r : ℂ) + (t : ℂ) * I).im := by simpa using ht
    exact (shadow_explicit M).2.2.2.1 ⟨_, him⟩
  obtain ⟨hE, εu, y₀, Cu, hεu, _, _, hbu⟩ := hpp
  have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
  obtain ⟨p, ha, hcutAt, hcut, herr, hd⟩ :=
    exists_cutter_explicit_level σ hk hk1 E hE C N0 hN0_pos hN0_4 hN0_int hN
  have hz := hd (completion M) εu y₀ Cu hεu fun w _ hw ↦ hbu w hw
  rw [hσr] at hz
  refine ⟨Lζ, hLζ', hper', p, ha.1, ha.2, hcutAt, hcut, herr, ?_⟩
  set θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
  have hdiv : Tendsto (fun t : ℝ ↦ t / (2 * π)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t / (2 * π)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht (mul_pos two_pos Real.pi_pos)
  have h1 : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
        θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Lζ)) := by
    have := hz.sub (hLζ'.comp hdiv)
    rw [zero_sub] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht]
    have hrad : (radialTau r ht : ℂ) = (r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl
    have hn : nonholPart M (radialTau r ht : ℂ) =
        completion M (radialTau r ht) - M.holoPart (radialTau r ht : ℂ) := by
      have hpos : 0 < ((radialTau r ht : ℍ) : ℂ).im := (radialTau r ht).im_pos
      change completionC M _ - _ = _
      rw [completionC, dite_eq_left hpos]
    have hh : normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) =
        M.holoPart (radialTau r ht : ℂ) := by simp [normalisedH, TwentyFn.holoPart]
    simp only [Function.comp_apply]
    rw [← hrad, hn, hh]; ring
  have hee : ∀ a : ℂ, Tendsto (fun t : ℝ ↦ ee (a * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ee (a * (r : ℂ)))) := fun a ↦ by
    have hc : Continuous (fun t : ℝ ↦ ee (a * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))) := by
      unfold ee; fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨h1, ?_, ?_⟩
  · refine (h1.add ((hee (M.gammaExp : ℂ)).const_mul M.constShift)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht]
    change normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) - _ +
      M.constShift * ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) = _
    unfold normalisedH; ring
  · refine (((hee (-(M.gammaExp : ℂ))).mul h1).add_const M.constShift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht]
    change ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * _ + _ = _
    have hmul : ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) *
        ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) = 1 := by
      unfold ee; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    unfold normalisedH
    rw [Nat.cast_one, one_mul]
    linear_combination (M.series (ee (radialTau r ht : ℂ)) - M.constShift) * hmul

/-- **Row 7.9.7 (a)–(c) (`p6:thm:R2`), universal in `σ` and `N₀`**: for every
`M : TwentyFn`, every `r : ℚ`, and EVERY `σ ∈ SL(2, ℤ)` with `σ 1 0 = k > 0` and
`(σ 0 0 : ℚ) / k = r`, `ĥ_M` has a finite principal part `(E, C)` at `σ` with minimal (nonzero)
support `E`, and for EVERY positive multiple `N₀` of `4` clearing the denominators of `E`, there
exists `p : Polynomial ℂ` such that `θ_ζ(τ) = θ(τ) p(j(k² N₀ τ))` satisfies all clauses of
Theorem `p6:thm:R2` (a)–(c) and the unnormalised radial limit at explicit level `N = k² N₀`. -/
theorem R2_explicit_level_forall (M : TwentyFn) (r : ℚ)
    (σ : SL(2, ℤ)) {k : ℕ} (hk : 0 < k) (hk1 : σ 1 0 = (k : ℤ))
    (hσr : (σ 0 0 : ℚ) / (k : ℚ) = r) :
    ∃ (Lζ : ℂ) (E : Finset ℚ) (C : ℚ → ℂ),
      (∀ ν ∈ E, C ν ≠ 0) ∧
      HasFinitePrincipalPartAt (completion M) σ E C ∧
      Tendsto (fun t : ℝ ↦ nonholPart M ((r : ℂ) + (t : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      Tendsto (fun t : ℝ ↦ periodStar (shadowFn M) ((r : ℂ) + (t : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      ∀ (N0 : ℕ) (hN0_pos : 0 < N0), 4 ∣ N0 →
        (∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) →
        have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
        ∃ p : Polynomial ℂ,
          let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
          DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then θζ ⟨z, hz⟩ else 0)
            {z : ℂ | 0 < z.im} ∧
          (∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
            θζ (γ • τ) = nuTheta γ *
              sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
          WeaklyHolomorphicCutterAt 1 (k ^ 2 * N0) θζ ∧
          WeaklyHolomorphicCutter 1 θζ ∧
          (∃ K : ℝ, 0 < K ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
            ‖slashHalf θζ σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
              K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ))) ∧
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
              θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Lζ)) ∧
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            normalisedH M.series M.gammaExp 1 0 (radialTau r ht) -
              θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ))
            (𝓝 (-Lζ + M.constShift * ee ((M.gammaExp : ℂ) * (r : ℂ)))) ∧
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            M.series (ee (radialTau r ht : ℂ)) -
              ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * θζ (radialTau r ht) else 0)
            (𝓝[>] (0 : ℝ)) (𝓝 (ee (-(M.gammaExp : ℂ) * (r : ℂ)) * (-Lζ) + M.constShift)) := by
  obtain ⟨Lζ, hLζ⟩ := (nonholPart_radial_limit M r one_pos).1
  have hLζ' : Tendsto (fun t : ℝ ↦ nonholPart M ((r : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 Lζ) := by simpa using hLζ
  have hper' : Tendsto (fun t : ℝ ↦ periodStar (shadowFn M) ((r : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 Lζ) := by
    refine hLζ'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have him : 0 < ((r : ℂ) + (t : ℂ) * I).im := by simpa using ht
    exact (shadow_explicit M).2.2.2.1 ⟨_, him⟩
  obtain ⟨E₀, C, hpp₀⟩ := (completion_hasFinitePrincipalParts M one_pos).1 σ
  let E : Finset ℚ := E₀.filter fun ν ↦ C ν ≠ 0
  have hpp : HasFinitePrincipalPartAt (completion M) σ E C :=
    hasFinitePrincipalPartAt_filter_ne_zero hpp₀
  refine ⟨Lζ, E, C, fun ν hν ↦ (Finset.mem_filter.mp hν).2, hpp, hLζ', hper',
    fun N0 hN0_pos hN0_4 hN0_int ↦ ?_⟩
  obtain ⟨Lζ', hLζ'', _, p, hdiff, hmod, hcutAt, hcut, herr, h1, h2, h3⟩ :=
    R2_explicit_level_of_principalPart M r σ hk hk1 hσr E C hpp N0 hN0_pos hN0_4 hN0_int
  have hLeq : Lζ' = Lζ := tendsto_nhds_unique hLζ'' hLζ'
  subst hLeq
  exact ⟨p, hdiff, hmod, hcutAt, hcut, herr, h1, h2, h3⟩

/-- **Row 7.9.7 (d) (`p6:thm:R2`), dilated `(R2)` fully universal in `σ`, `(E, C)`, and `N₀`**: given ANY `M : TwentyFn`, ANY `r : ℚ`, ANY `L > 0`, ANY `σ ∈ SL(2, ℤ)` with
`σ 1 0 = k > 0` and `(σ 0 0 : ℚ) / k = r`, ANY finite principal part `(E, C)` of `τ ↦ ĥ_M(L τ)`
at `σ`, and ANY `N₀ > 0` with `4 ∣ N₀` and `N₀ · E ⊆ ℤ`, produces `p : Polynomial ℂ` such that
`θ_{ζ,L}(τ) = θ(τ) p(j(k² N₀ τ))` satisfies holomorphy on `ℍ`, `Γ₀(k² N₀)` modularity with
multiplier `ν_θ`, `WeaklyHolomorphicCutterAt 1 (k² N₀) θ_{ζ,L}`,
`WeaklyHolomorphicCutter 1 θ_{ζ,L}`, the exponential error bound at `σ`, and radial limit `-Λ`. -/
theorem R2_dilated_twenty_explicit_level_of_principalPart (M : TwentyFn) (r : ℚ)
    {L : ℕ} (hL : 0 < L)
    (σ : SL(2, ℤ)) {k : ℕ} (hk : 0 < k) (hk1 : σ 1 0 = (k : ℤ))
    (hσr : (σ 0 0 : ℚ) / (k : ℚ) = r)
    (E : Finset ℚ) (C : ℚ → ℂ)
    (hpp : HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hL τ)) σ E C)
    (N0 : ℕ) (hN0_pos : 0 < N0) (hN0_4 : 4 ∣ N0)
    (hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) :
    ∃ Λ : ℂ,
      Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 Λ) ∧
      have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
      ∃ p : Polynomial ℂ,
        let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
        DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then θζ ⟨z, hz⟩ else 0)
          {z : ℂ | 0 < z.im} ∧
        (∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
          θζ (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
        WeaklyHolomorphicCutterAt 1 (k ^ 2 * N0) θζ ∧
        WeaklyHolomorphicCutter 1 θζ ∧
        (∃ K : ℝ, 0 < K ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
          ‖slashHalf θζ σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
            K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ))) ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
            θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Λ)) := by
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  obtain ⟨Λ, hΛ⟩ := (nonholPart_radial_limit M r hLq).1
  have hΛ' : Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 Λ) := by simpa using hΛ
  obtain ⟨hE, εu, y₀, Cu, hεu, _, _, hbu⟩ := hpp
  have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
  obtain ⟨p, ha, hcutAt, hcut, herr, hd⟩ :=
    exists_cutter_explicit_level σ hk hk1 E hE C N0 hN0_pos hN0_4 hN0_int hN
  have hz := hd (fun τ ↦ completion M (scaleUHP L hL τ)) εu y₀ Cu hεu fun w _ hw ↦ hbu w hw
  rw [hσr] at hz
  refine ⟨Λ, hΛ', p, ha.1, ha.2, hcutAt, hcut, herr, ?_⟩
  have hdiv : Tendsto (fun t : ℝ ↦ t / (2 * Real.pi)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t / (2 * Real.pi)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht (mul_pos two_pos Real.pi_pos)
  have := hz.sub (hΛ'.comp hdiv)
  rw [zero_sub] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [dite_eq_left ht, dite_eq_left ht]
  have hrad : (L : ℂ) * ((r : ℂ) + ((t / (2 * Real.pi) : ℝ) : ℂ) * I) =
      ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) := rfl
  have hn : nonholPart M ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) =
      completion M (scaleUHP L hL (radialTau r ht)) -
        M.holoPart ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) := by
    have hpos : 0 < ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ).im :=
      (scaleUHP L hL (radialTau r ht)).im_pos
    change completionC M _ - _ = _
    rw [completionC, dite_eq_left hpos]
  have hh : normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) =
      M.holoPart ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) := by
    simp only [normalisedH, TwentyFn.holoPart]
    have e2 : ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) =
        (L : ℂ) * ((radialTau r ht : ℍ) : ℂ) := rfl
    rw [e2]; push_cast; congr 2; ring
  simp only [Function.comp_apply]
  rw [hrad, hn, hh]; ring

/-- **Row 7.9.7 (d) (`p6:thm:R2`), dilated `(R2)` universal in `σ` and `N₀`**:
for every `M : TwentyFn`, every `r : ℚ`, every `L > 0`, and EVERY `σ ∈ SL(2, ℤ)` with
`σ 1 0 = k > 0` and `(σ 0 0 : ℚ) / k = r`, `τ ↦ ĥ_M(L τ)` has a finite principal part `(E, C)`
at `σ` with minimal (nonzero) support `E`, and for EVERY positive multiple `N₀` of `4` clearing
the denominators of `E`, there exists `p : Polynomial ℂ` such that
`θ_{ζ,L}(τ) = θ(τ) p(j(k² N₀ τ))` satisfies all clauses of Theorem `p6:thm:R2` (d) at explicit
level `N = k² N₀`. -/
theorem R2_dilated_twenty_explicit_level_forall (M : TwentyFn) (r : ℚ) {L : ℕ} (hL : 0 < L)
    (σ : SL(2, ℤ)) {k : ℕ} (hk : 0 < k) (hk1 : σ 1 0 = (k : ℤ))
    (hσr : (σ 0 0 : ℚ) / (k : ℚ) = r) :
    ∃ (Λ : ℂ) (E : Finset ℚ) (C : ℚ → ℂ),
      (∀ ν ∈ E, C ν ≠ 0) ∧
      HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hL τ)) σ E C ∧
      Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 Λ) ∧
      ∀ (N0 : ℕ) (hN0_pos : 0 < N0), 4 ∣ N0 →
        (∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) →
        have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
        ∃ p : Polynomial ℂ,
          let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
          DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then θζ ⟨z, hz⟩ else 0)
            {z : ℂ | 0 < z.im} ∧
          (∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
            θζ (γ • τ) = nuTheta γ *
              sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
          WeaklyHolomorphicCutterAt 1 (k ^ 2 * N0) θζ ∧
          WeaklyHolomorphicCutter 1 θζ ∧
          (∃ K : ℝ, 0 < K ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
            ‖slashHalf θζ σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
              K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ))) ∧
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
              θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Λ)) := by
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  obtain ⟨Λ, hΛ⟩ := (nonholPart_radial_limit M r hLq).1
  have hΛ' : Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 Λ) := by simpa using hΛ
  obtain ⟨E₀, C, hpp₀⟩ := (completion_hasFinitePrincipalParts M hL).2 σ
  let E : Finset ℚ := E₀.filter fun ν ↦ C ν ≠ 0
  have hpp : HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hL τ)) σ E C :=
    hasFinitePrincipalPartAt_filter_ne_zero hpp₀
  refine ⟨Λ, E, C, fun ν hν ↦ (Finset.mem_filter.mp hν).2, hpp, hΛ',
    fun N0 hN0_pos hN0_4 hN0_int ↦ ?_⟩
  obtain ⟨Λ', hΛ'', p, hdiff, hmod, hcutAt, hcut, herr, hlim⟩ :=
    R2_dilated_twenty_explicit_level_of_principalPart M r hL σ hk hk1 hσr E C hpp N0
      hN0_pos hN0_4 hN0_int
  have hLeq : Λ' = Λ := tendsto_nhds_unique hΛ'' hΛ'
  subst hLeq
  exact ⟨p, hdiff, hmod, hcutAt, hcut, herr, hlim⟩

end MockTheta.SeventeenFunctions
