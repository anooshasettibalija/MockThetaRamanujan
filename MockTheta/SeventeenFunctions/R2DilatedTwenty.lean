import MockTheta.SeventeenFunctions.R2Explicit

/-!
# Condition (R2) in the dilated normalisation for all twenty functions

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (Theorem 7.9.7(d), TeX l. 18574, l. 18588).

Proves (R2) in the dilated normalisation for all twenty functions.

The TeX: for `M` one of the seventeen or one of `ω, ρ, ν` and every integer `L ≥ 1`, (R2) holds
for `h_{M,L}(τ) = h_M(Lτ) = q^{Lγ}(M(q^L) - c_M)`: for every root of unity there is a weakly
holomorphic modular form `θ_{ζ,L}` of weight `1/2` on some `Γ₀(N)` with the theta multiplier
such that the radial limit of `h_{M,L} - θ_{ζ,L}` exists.

## Main declarations
* `MockTheta.SeventeenFunctions.R2_dilated_twenty` — derived from `R2_explicit` at `L r` and
  `cutterClass_closed`: all twenty functions, every `L ≥ 1`, every rational `r`; the cutter is
  only claimed to be in the class of Definition 7.2.5 (theta multiplier on some `Γ(N')`).
  Weaker than (d) in the group.
* `MockTheta.SeventeenFunctions.R2_dilated_twenty_Gamma0` — the proof of the TeX: the cutter is
  `θ(τ) p(j(Nτ))`, `4 ∣ N`, with the law of weight `1/2` and multiplier `ν_θ` on `Γ₀(N)`, and in
  the class. Matches (d); the limit is also identified, as minus the radial limit of the dilated
  non-holomorphic part. `r` is any rational (TeX: `0 ≤ h/k < 1`).

## Numbered statements
None; this file adds counterparts of row `7.9.7` (declared in
`MockTheta.SeventeenFunctions.R2Cutter`), whose statement is unchanged.
-/

open Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups
open MockTheta.FifthOrderVector.Theta (ee scaleUHP thetaZero nuTheta)
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.SeventeenFunctions.R2 (jN)

namespace MockTheta.SeventeenFunctions

open private exists_sl2_cusp from MockTheta.SeventeenFunctions.R2Cutter

/-- **Theorem 7.9.7(d)** for all twenty functions (`ω, ν, ρ` included): for every rational `r` and every
`L ≥ 1` there is a cutter of weight `1/2` such that `q^{Lγ}(M(q^L) - c_M)` minus the cutter has a finite
radial limit at `r`. -/
theorem R2_dilated_twenty (M : TwentyFn) (r : ℚ) {L : ℕ} (hL : 0 < L) :
    ∃ (θ : ℍ → ℂ) (LL : ℂ), WeaklyHolomorphicCutter 1 θ ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
          θ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 LL) := by
  obtain ⟨Lζ, -, -, N, hN, p, -, -, hcut, h1, -, -⟩ := R2_explicit M ((L : ℚ) * r)
  let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨fun τ ↦ θζ (scaleUHP L hL τ), -Lζ, (cutterClass_closed hcut hL 0).1, ?_⟩
  have hmul : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ (L : ℝ) * t) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hLr ht
  refine (h1.comp hmul).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hLt : 0 < (L : ℝ) * t := mul_pos hLr ht
  simp only [Function.comp_apply]
  rw [dite_eq_left hLt, dite_eq_left ht]
  have e : radialTau ((L : ℚ) * r) hLt = scaleUHP L hL (radialTau r ht) := by
    apply UpperHalfPlane.ext
    simp only [radialTau, scaleUHP, UpperHalfPlane.coe_mk]
    push_cast
    ring
  rw [e]
  have hn : normalisedH M.series M.gammaExp 1 M.constShift (scaleUHP L hL (radialTau r ht)) =
      normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) := by
    unfold normalisedH
    have e1 : (M.gammaExp : ℂ) * ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) =
        (((L : ℚ) * M.gammaExp : ℚ) : ℂ) * ((radialTau r ht : ℍ) : ℂ) := by
      simp only [scaleUHP, UpperHalfPlane.coe_mk]; push_cast; ring
    have e2 : ((1 : ℕ) : ℂ) * ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) =
        (L : ℂ) * ((radialTau r ht : ℍ) : ℂ) := by
      simp only [scaleUHP, UpperHalfPlane.coe_mk]; push_cast; ring
    rw [e1, e2]
  rw [hn]

/-- **Theorem 7.9.7(d)** for all twenty functions, with the cutter `θ · p(j(Nτ))` on `Γ₀(N)`, `4 ∣ N`, with the
theta multiplier: the radial limit at `r` of `q^{Lγ}(M(q^L) - c_M) - θ_{ζ,L}` is `-Λ`, where `Λ` is the radial limit of
`g_M^*(Lτ)` (`nonholPart`). -/
theorem R2_dilated_twenty_Gamma0 (M : TwentyFn) (r : ℚ) {L : ℕ} (hL : 0 < L) :
    ∃ Λ : ℂ,
      Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 Λ) ∧
      ∃ (N : ℕ) (hN : 0 < N) (p : Polynomial ℂ), 4 ∣ N ∧
        let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)
        (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
          θζ (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
        WeaklyHolomorphicCutter 1 θζ ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
            θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Λ)) := by
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  obtain ⟨Λ, hΛ⟩ := (nonholPart_radial_limit M r hLq).1
  have hΛ' : Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 Λ) := by simpa using hΛ
  refine ⟨Λ, hΛ', ?_⟩
  obtain ⟨σ, hσ0, hσr⟩ := exists_sl2_cusp r
  set k : ℕ := (σ 1 0).natAbs with hkdef
  have hk : 0 < k := Int.natAbs_pos.mpr hσ0.ne'
  have hk1 : σ 1 0 = (k : ℤ) := (Int.natAbs_of_nonneg hσ0.le).symm
  obtain ⟨E, C, hE, εu, y₀, Cu, hεu, hy₀, hCu, hbu⟩ :=
    (completion_hasFinitePrincipalParts M hL).2 σ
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
  have hz := hd (fun τ ↦ completion M (scaleUHP L hL τ)) εu y₀ Cu hεu fun w _ hw ↦ hbu w hw
  rw [hσr] at hz
  refine ⟨k ^ 2 * N0, hN, p, dvd_mul_of_dvd_right (dvd_mul_right 4 _) _, ha.2, hb, ?_⟩
  set θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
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
    have hpos : 0 < ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ).im := (scaleUHP L hL (radialTau r ht)).im_pos
    change completionC M _ - _ = _
    rw [completionC, dite_eq_left hpos]
  have hh : normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) =
      M.holoPart ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) := by
    simp only [normalisedH, TwentyFn.holoPart]
    have e2 : ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) = (L : ℂ) * ((radialTau r ht : ℍ) : ℂ) := rfl
    rw [e2]; push_cast; congr 2; ring
  simp only [Function.comp_apply]
  rw [hrad, hn, hh]; ring

end MockTheta.SeventeenFunctions
