import MockTheta.SeventeenFunctions.PrincipalPartStability

/-!
# Explicit forms of the (R2) lemmas

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (rows 7.9.2, 7.9.3, 7.9.5(d), 7.9.7, 7.9.10).

Explicit forms of rows 7.9.2, 7.9.3, 7.9.5(d), 7.9.7 and 7.9.10: the Laurent series of `j` with
leading coefficient `1`, the coefficient `c 0 = 1` in 7.9.3(b), the decay hypothesis of 7.9.5(d)
only for `y ≥ y₀`, and the limit values `-L_ζ`, `-L_ζ + c_M e(γr)`, `e(-γr)(-L_ζ) + c_M` with the
form `θ · p(j(Nτ))` of the cutter, for all twenty functions. All proofs are corollaries of
existing theorems.

## Main declarations
* `MockTheta.SeventeenFunctions.j_laurent` — the Laurent series of `j`.
* `MockTheta.SeventeenFunctions.jN_cusps_explicit` — `j_N` at cusps with `c 0 = 1`.
* `MockTheta.SeventeenFunctions.exists_cutter_eventual` — cutters under eventual decay.
* `MockTheta.SeventeenFunctions.R2_explicit` — explicit limit values and cutter form for all twenty functions.

## Numbered statements
None; this file adds explicit forms of rows declared in `MockTheta.SeventeenFunctions.R2Cutter`,
whose statements are unchanged.
-/

open Complex Real Filter Topology Set
open scoped MatrixGroups UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP thetaZero)
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.SeventeenFunctions.R2 (jN jInv)

namespace MockTheta.SeventeenFunctions

open private exists_sl2_cusp from MockTheta.SeventeenFunctions.R2Cutter
open private dil_affineUHP_matrix_factor from MockTheta.SeventeenFunctions.MockModular

/-- **Row 7.9.2 (J3), Laurent form.** `j(z) = ∑_{n ≥ -1} c(n) e(nz)` with `c(-1) = 1`, absolutely
convergent on `ℍ` (indices shifted by one). -/
theorem j_laurent : ∃ c : ℕ → ℂ, c 0 = 1 ∧ ∀ z : ℍ,
    Summable (fun n : ℕ ↦ ‖c n * ee ((((n : ℤ) - 1 : ℤ) : ℂ) * (z : ℂ))‖) ∧
    HasSum (fun n : ℕ ↦ c n * ee ((((n : ℤ) - 1 : ℤ) : ℂ) * (z : ℂ))) (jInv z) := by
  obtain ⟨-, -, Ψ, hΨ, h0, hj⟩ := R2.j_facts
  have hball : {q : ℂ | ‖q‖ < 1} = Metric.ball (0 : ℂ) 1 := by ext q; simp
  rw [hball] at hΨ
  refine ⟨fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n Ψ 0, by simp [h0], fun z ↦ ?_⟩
  have hq : ee (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    unfold ee; rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hzp : 0 < (z : ℂ).im := z.im_pos
    have e : (2 * π * I * (z : ℂ)).re = -(2 * π * (z : ℂ).im) := by simp [Complex.mul_re]
    rw [e]
    have : 0 < 2 * π * (z : ℂ).im := mul_pos (by positivity) hzp
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1) (f := Ψ) hΨ hq
  have hs : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n Ψ 0) *
      ee ((((n : ℤ) - 1 : ℤ) : ℂ) * (z : ℂ))) (jInv z) := by
    rw [hj z]
    refine (hT.mul_left (ee (-(z : ℂ)))).congr_fun fun n ↦ ?_
    have : ee ((((n : ℤ) - 1 : ℤ) : ℂ) * (z : ℂ)) = ee (-(z : ℂ)) * ee (z : ℂ) ^ n := by
      unfold ee; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, sub_zero, smul_eq_mul, smul_eq_mul]; ring
  exact ⟨hs.summable.norm, hs⟩

/-- **Row 7.9.3(b), full form.** One coefficient sequence `c` with `c 0 = 1` works for every
`σ'`; `j_N(σ'w) = j((gw + b'')/D')`, and the series has exactly one negative exponent, `-g/D'`. -/
theorem jN_cusps_explicit {N : ℕ} (hN : 0 < N) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ ∀ σ' : SL(2, ℤ),
      ∃ (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'), g * D' = N ∧ ∀ w : ℍ,
        jN N hN (σ' • w) = jInv (affineUHP g D' b'' hg hD' w) ∧
        Summable (fun n : ℕ ↦ ‖c n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
          ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ))‖) ∧
        HasSum (fun n : ℕ ↦ c n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
          ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ))) (jN N hN (σ' • w)) := by
  obtain ⟨c, hc0, hc⟩ := j_laurent
  refine ⟨c, hc0, fun σ' ↦ ?_⟩
  obtain ⟨σ'', g, D', b'', hg, hD', hgD, hact, -⟩ :=
    dil_affineUHP_matrix_factor N 1 0 hN one_pos σ'
  refine ⟨g, D', b'', hg, hD', by simpa using hgD, fun w ↦ ?_⟩
  have e1 : jN N hN (σ' • w) = jInv (affineUHP g D' b'' hg hD' w) := by
    have : scaleUHP N hN (σ' • w) = affineUHP N 1 0 hN one_pos (σ' • w) := by
      apply UpperHalfPlane.ext
      change (N : ℂ) * ((σ' • w : ℍ) : ℂ) =
        ((N : ℂ) * ((σ' • w : ℍ) : ℂ) + ((0 : ℤ) : ℂ)) / ((1 : ℕ) : ℂ)
      simp
    have h2 : jN N hN (σ' • w) = jInv (scaleUHP N hN (σ' • w)) := rfl
    exact h2.trans ((congrArg jInv (this.trans (hact w))).trans (R2.j_facts.2.1 σ'' _))
  have e2 : (fun n : ℕ ↦ c n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
      ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ))) =
      fun n : ℕ ↦ c n * ee ((((n : ℤ) - 1 : ℤ) : ℂ) * (affineUHP g D' b'' hg hD' w : ℂ)) := by
    funext n
    have hadd : ∀ a b : ℂ, ee a * ee b = ee (a + b) := fun a b ↦ by
      unfold ee; rw [← Complex.exp_add]; ring_nf
    have hz : (affineUHP g D' b'' hg hD' w : ℂ) = ((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ) := rfl
    rw [mul_assoc, hadd, hz]
    refine congrArg (fun x ↦ c n * ee x) ?_
    push_cast
    rw [div_mul_eq_mul_div, ← add_div, ← mul_div_assoc]
    ring
  have e3 := congrFun e2
  obtain ⟨hs1, hs2⟩ := hc (affineUHP g D' b'' hg hD' w)
  refine ⟨e1, ?_, ?_⟩
  · refine hs1.congr fun n ↦ ?_
    rw [← e3 n]
  · rw [e1, e2]; exact hs2

private lemma re_coords (σ : SL(2, ℤ)) {k : ℕ} (hk : 0 < k) (hk1 : σ 1 0 = (k : ℤ)) {t : ℝ}
    (ht : 0 < t) :
    ((σ⁻¹ • radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht : ℍ) : ℂ) =
      -((σ 1 1 : ℂ) / (k : ℂ)) + (((2 * π / ((k : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) := by
  have hcop : Int.gcd (σ 0 0) k = 1 := by
    have d : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact σ.det_coe
    rw [hk1] at d
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨σ 1 1, -σ 0 1, by linarith⟩
  exact ((radial_growth_of_principal_part (fun _ ↦ 0) 1 hk hcop σ rfl hk1 ∅ 0 (by simp)
    ⟨1, 1, 1, one_pos, one_pos, one_pos, fun t ht ↦ by
      intro wt _; simp [slashHalfInt]; positivity⟩).1 t ht).1

/-- **Row 7.9.5(d) with the decay only near the cusp.** `θ_P` as in
`R2.exists_cutter_with_principal_part`; the bound for `u|σ - P` is needed only on the line
`Re w = -d/k` for `Im w ≥ y₀`, for some `y₀`. Parts (a)–(c) are repeated. -/
theorem exists_cutter_eventual (σ : SL(2, ℤ)) {k : ℕ} (hk : 0 < k) (hk1 : σ 1 0 = (k : ℤ))
    (E : Finset ℚ) (hE : ∀ ν ∈ E, ν ≤ 0) (C : ℚ → ℂ)
    (N0 : ℕ) (hN0_pos : 0 < N0) (hN0_4 : 4 ∣ N0)
    (hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) (hN : 0 < k ^ 2 * N0) :
    ∃ p : Polynomial ℂ,
      let θP : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
      (DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then θP ⟨z, hz⟩ else 0)
          {z : ℂ | 0 < z.im} ∧
        ∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
          θP (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θP τ) ∧
      WeaklyHolomorphicCutter 1 θP ∧
      (∃ K : ℝ, 0 < K ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
        ‖slashHalf θP σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
          K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ))) ∧
      ∀ (u : ℍ → ℂ) (εu y₀ K' : ℝ), 0 < εu →
        (∀ w : ℍ, (w : ℂ).re = -((σ 1 1 : ℝ) / (k : ℝ)) → y₀ ≤ (w : ℂ).im →
          ‖slashHalf u σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
            K' * Real.exp (-εu * (w : ℂ).im)) →
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          u (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht) -
            θP (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hk0 : 0 < σ 1 0 := by rw [hk1]; exact_mod_cast hk
  have hkk : (σ 1 0).natAbs = k := by rw [hk1]; simp
  subst hkk
  obtain ⟨p, ha, hb, ⟨K, hK, hc⟩, hd⟩ :=
    R2.exists_cutter_with_principal_part σ hk0 E hE C N0 hN0_pos hN0_4 hN0_int
  refine ⟨p, ha, hb, ⟨K, hK, hc⟩, fun u εu y₀ K' hεu hu ↦ ?_⟩
  set k : ℕ := (σ 1 0).natAbs
  set θP : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
  let u' : ℍ → ℂ := fun τ ↦ if y₀ ≤ ((σ⁻¹ • τ : ℍ) : ℂ).im then u τ else θP τ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0R : (0 : ℝ) < N0 := by exact_mod_cast hN0_pos
  have hmin : 0 < min εu (2 * π / N0) := lt_min hεu (by positivity)
  have hlim := hd u' (min εu (2 * π / N0)) hmin
    ⟨max K' 0 + K, by positivity, fun y hy ↦ by
      intro wy
      have hy0 : (0 : ℝ) < y := by linarith
      have him : (wy : ℂ).im = y := by
        change (-((σ 1 1 : ℂ) / ((k : ℕ) : ℂ)) + (y : ℂ) * I).im = y
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          ← Complex.ofReal_neg]
        simp
      have hre : (wy : ℂ).re = -((σ 1 1 : ℝ) / (k : ℝ)) := by
        change (-((σ 1 1 : ℂ) / ((k : ℕ) : ℂ)) + (y : ℂ) * I).re = _
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          ← Complex.ofReal_neg]
        simp
      have hinv : σ⁻¹ • σ • wy = wy := inv_smul_smul σ wy
      by_cases hyy : y₀ ≤ y
      · have e : slashHalf u' σ wy = slashHalf u σ wy := by
          simp only [slashHalf, u', hinv, him, hyy, ite_true]
        change ‖slashHalf u' σ wy - _‖ ≤ _
        rw [e]
        refine (hu wy hre (by rw [him]; exact hyy)).trans ?_
        rw [him]
        have h1 : Real.exp (-εu * y) ≤ Real.exp (-min εu (2 * π / N0) * y) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_left εu (2 * π / (N0 : ℝ))])
        calc K' * Real.exp (-εu * y) ≤ max K' 0 * Real.exp (-εu * y) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
          _ ≤ (max K' 0 + K) * Real.exp (-min εu (2 * π / N0) * y) :=
              mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by positivity)
      · have e : slashHalf u' σ wy = slashHalf θP σ wy := by
          simp only [slashHalf, u', hinv, him, hyy, ite_false]
        change ‖slashHalf u' σ wy - _‖ ≤ _
        rw [e]
        refine (hc wy (by rw [him]; exact hy)).trans ?_
        rw [him]
        have h1 : Real.exp (-2 * π * y / N0) ≤ Real.exp (-min εu (2 * π / N0) * y) := by
          refine Real.exp_le_exp.mpr ?_
          have : -2 * π * y / N0 = -(2 * π / N0) * y := by ring
          rw [this]
          nlinarith [min_le_right εu (2 * π / (N0 : ℝ))]
        exact mul_le_mul (by linarith [le_max_right K' 0]) h1 (Real.exp_pos _).le (by positivity)⟩
  refine hlim.congr' ?_
  have hpos : 0 < 2 * π / ((k : ℝ) ^ 2 * (max y₀ 1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
  obtain ⟨ht0, ht1⟩ := ht
  rw [dite_eq_left ht0, dite_eq_left ht0]
  have hw := re_coords σ hk hk1 ht0
  have him : ((σ⁻¹ • radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht0 : ℍ) : ℂ).im =
      2 * π / ((k : ℝ) ^ 2 * t) := by
    have h0 : ((σ 1 1 : ℂ) / (k : ℂ)).im = 0 := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_im]
    rw [hw, Complex.add_im, Complex.neg_im, h0, Complex.im_ofReal_mul, Complex.I_im]
    ring
  have hy : y₀ ≤ ((σ⁻¹ • radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht0 : ℍ) : ℂ).im := by
    rw [him]
    refine (le_max_left y₀ 1).trans ?_
    rw [lt_div_iff₀ (by positivity)] at ht1
    rw [le_div_iff₀ (by positivity)]
    linarith
  change (if _ then _ else _) - _ = _
  rw [ite_eq_left hy]

/-- **Rows 7.9.7 (a)–(c) and 7.9.10, explicit form, for all twenty functions.** For every rational
`r`, with `L_ζ` the radial limit of the non-holomorphic part `N_M = g_M^*` at `r`, there are
`N > 0` with `4 ∣ N` and a polynomial `p` such that `θ_ζ = θ · p(j(Nτ))` satisfies the law of weight
`1/2` with `ν_θ` on `Γ₀(N)`, lies in the class of cutters, and the radial limits at `r` of
`h_M - θ_ζ`, `q^γ M - θ_ζ` and `M - q^{-γ} θ_ζ` are `-L_ζ`, `-L_ζ + c_M e(γr)` and
`e(-γr)(-L_ζ) + c_M`. -/
theorem R2_explicit (M : TwentyFn) (r : ℚ) :
    ∃ Lζ : ℂ,
      Tendsto (fun t : ℝ ↦ nonholPart M ((r : ℂ) + (t : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      Tendsto (fun t : ℝ ↦ periodStar (shadowFn M) ((r : ℂ) + (t : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      ∃ (N : ℕ) (hN : 0 < N) (p : Polynomial ℂ), 4 ∣ N ∧
        let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)
        (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
          θζ (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
        WeaklyHolomorphicCutter 1 θζ ∧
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
  refine ⟨Lζ, hLζ', ?_, ?_⟩
  · refine hLζ'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have him : 0 < ((r : ℂ) + (t : ℂ) * I).im := by simpa using ht
    exact (shadow_explicit M).2.2.2.1 ⟨_, him⟩
  obtain ⟨σ, hσ0, hσr⟩ := exists_sl2_cusp r
  set k : ℕ := (σ 1 0).natAbs with hkdef
  have hk : 0 < k := Int.natAbs_pos.mpr hσ0.ne'
  have hk1 : σ 1 0 = (k : ℤ) := (Int.natAbs_of_nonneg hσ0.le).symm
  obtain ⟨E, C, hE, εu, y₀, Cu, hεu, hy₀, hCu, hbu⟩ :=
    (completion_hasFinitePrincipalParts M one_pos).1 σ
  let N0 : ℕ := 4 * ∏ ν ∈ E, ν.den
  have hN0_pos : 0 < N0 := mul_pos (by norm_num) (Finset.prod_pos fun ν _ ↦ ν.pos)
  have hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ) := by
    intro ν hν
    obtain ⟨t, ht⟩ : ν.den ∣ N0 := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hν) 4
    refine ⟨(t : ℤ) * ν.num, ?_⟩
    have hnum : (ν.den : ℚ) * ν = (ν.num : ℚ) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num ν
    rw [ht]; push_cast; linear_combination (t : ℚ) * hnum
  have hN : 0 < k ^ 2 * N0 := by positivity
  obtain ⟨p, ha, hb, -, hd⟩ := exists_cutter_eventual σ hk hk1 E hE C N0 hN0_pos
    (dvd_mul_right 4 _) hN0_int hN
  have hz := hd (completion M) εu y₀ Cu hεu fun w _ hw ↦ hbu w hw
  rw [hσr] at hz
  refine ⟨k ^ 2 * N0, hN, p, dvd_mul_of_dvd_right (dvd_mul_right 4 _) _, ha.2, hb, ?_⟩
  set θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
  have hdiv : Tendsto (fun t : ℝ ↦ t / (2 * π)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t / (2 * π)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht (mul_pos two_pos Real.pi_pos)
  have hL := hLζ'.comp hdiv
  have h1 : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
        θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Lζ)) := by
    have := hz.sub hL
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
      (𝓝[>] (0 : ℝ)) (𝓝 (ee (a * (r : ℂ)))) := by
    intro a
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

end MockTheta.SeventeenFunctions
