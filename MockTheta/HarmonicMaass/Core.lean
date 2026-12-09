import Mathlib
import MockTheta.HarmonicMaass.Defs
import MockTheta.HarmonicMaass.Harmonic
import MockTheta.HarmonicMaass.Pairing

/-!
# The core theorem and Ramanujan's condition (R3)

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.5 The core theorem, §9.6 The weight is forced, §9.7 Ramanujan's condition (R3).

The expansion of a weakly holomorphic form at every cusp, radial boundedness of the
non-holomorphic part, density of orbits, the comparison at one cusp, the core theorem (no
weakly holomorphic form of any real weight cuts off the singularities), its corollary for the
holomorphic part, equality of the weights of two cutters, and (R3) for one function under
hypotheses (P1)–(P3), in the normalised and unnormalised readings.

## Main declarations
* `weaklyHolomorphic_cusp_expansion` — Lemma 9.5.2 (`p8:lem:gexp`).
* `nonholomorphic_part_radially_bounded` — Lemma 9.5.3 (`p8:lem:Fminusradial`), with a quasi-period `(h, θ)` as hypothesis.
* `finiteIndex_orbit_dense` — Lemma 9.5.4 (`p8:lem:orbits`).
* `cusp_comparison` — Lemma 9.5.5 (`p8:lem:cuspcompare`).
* `R3_core` — Theorem 9.5.6 (`p8:thm:gor1`), the core theorem.
* `R1_abstract` — Corollary 9.5.7 (`p8:cor:R1abstract`).
* `same_weight_of_same_singularities` — Lemma 9.6.1 (`p8:lem:weights`).
* `R3_all_seventeen` — Theorem 9.7.1 (`p8:thm:gor2`); despite its name, about one function `M`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.10.7`, `7.10.8`, `9.5.2`,
`9.5.3`, `9.5.4`, `9.5.5`, `9.5.6`, `9.5.7`, `9.6.1`, `9.7.1`.

Notes. `nonholomorphic_part_radially_bounded` takes the quasi-period `(h, θ)` at `∞` as a
hypothesis; the unconditional form is `nonholomorphic_part_radially_bounded_unconditional`
(`HarmonicMaass/FullClauses.lean`), and its version with the TeX reading of "radially bounded"
is `nonholomorphic_part_radially_bounded_unconditional_TeX`
(`HarmonicMaass/RadialBoundTeXReading.lean`). The hypothesis `hM` of `R3_all_seventeen` is not
used; `R3_abstract_clean` drops it.
-/

namespace MockTheta.HarmonicMaass

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate
open MockTheta.FifthOrderVector.Theta (ee)

/-- The real Möbius action `A y = (a y + b)/(c y + d)` on `ℝ` (the value at the pole is
irrelevant in every use below: only limits and points with `c y + d ≠ 0` are used). -/
noncomputable def mobReal (A : SL(2, ℤ)) (y : ℝ) : ℝ :=
  ((A 0 0 : ℝ) * y + (A 0 1 : ℝ)) / ((A 1 0 : ℝ) * y + (A 1 1 : ℝ))

private lemma det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

private lemma jAut_ne_zero (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : jAut γ τ ≠ 0 := by
  intro h
  have hτ' : 0 < τ.im := hτ
  have him := congrArg Complex.im h
  simp [jAut] at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h
    simp [jAut, hc] at hre
    have := det_SL γ
    rw [show (γ 1 1 : ℂ) = 0 by exact_mod_cast hre, show (γ 1 0 : ℂ) = 0 by exact_mod_cast hc]
      at this
    simp at this
  · linarith

private lemma mob_im (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    (mob γ τ).im = τ.im / Complex.normSq (jAut γ τ) := by
  have hdet : ((γ 0 0 : ℤ) : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [mob, Complex.div_im]
  simp only [jAut, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_add]
  rw [← sub_div]
  congr 1
  linear_combination τ.im * hdet

private lemma mob_mem (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : mob γ τ ∈ uhp := by
  show 0 < (mob γ τ).im
  rw [mob_im γ hτ]
  exact div_pos hτ (Complex.normSq_pos.2 (jAut_ne_zero γ hτ))

private lemma hasDerivAt_mob (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    HasDerivAt (mob γ) (1 / jAut γ τ ^ 2) τ := by
  have hj := jAut_ne_zero γ hτ
  have h1 : HasDerivAt (fun z : ℂ ↦ (γ 0 0 : ℂ) * z + γ 0 1) (γ 0 0 : ℂ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
  have h2 : HasDerivAt (jAut γ) (γ 1 0 : ℂ) τ := by
    unfold jAut
    simpa using ((hasDerivAt_id τ).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  refine (h1.div h2 hj).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hj) (pow_ne_zero 2 hj)]
  have := det_SL γ
  simp only [jAut] at hj ⊢
  linear_combination ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * this

private lemma differentiableAt_jAut_cpow (γ : SL(2, ℤ)) (s : ℂ) {τ : ℂ} (hτ : τ ∈ uhp) :
    DifferentiableAt ℂ (fun z ↦ jAut γ z ^ s) τ := by
  by_cases hc : (γ 1 0 : ℂ) = 0
  · have : (fun z ↦ jAut γ z ^ s) = fun _ ↦ (γ 1 1 : ℂ) ^ s := by
      funext z; simp [jAut, hc]
    rw [this]; exact differentiableAt_const _
  · have hτ' : 0 < τ.im := hτ
    have hslit : jAut γ τ ∈ Complex.slitPlane := by
      refine Or.inr ?_
      simp only [jAut, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero]
      exact mul_ne_zero (by exact_mod_cast hc) hτ'.ne'
    have hd : DifferentiableAt ℂ (jAut γ) τ := by unfold jAut; fun_prop
    exact hd.cpow (differentiableAt_const _) hslit


private lemma slashR_diff {w : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g uhp) (A : SL(2, ℤ)) :
    DifferentiableOn ℂ (slashR w g A) uhp := by
  intro τ hτ
  have hU : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold slashR
  refine (differentiableAt_jAut_cpow A _ hτ).mul ?_
  exact (hg.differentiableAt (hU.mem_nhds (mob_mem A hτ))).comp τ (hasDerivAt_mob A hτ).differentiableAt

private lemma norm_ee_mul (x : ℝ) (τ : ℂ) : ‖ee ((x : ℂ) * τ)‖ = Real.exp (-2 * π * x * τ.im) := by
  unfold ee; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

/-! ### Row 9.5.2: expansion of a weakly holomorphic form at every cusp (`p8:lem:gexp`) -/

/-- **Lemma 9.5.2** (`p8:lem:gexp`). For a weakly holomorphic form `g` of real weight `λ` and
`A ∈ SL₂(ℤ)`: `g ‖_λ A = Q_A + b_A(0) + O(e^{-εv})` uniformly in `u`, where
`Q_A + b_A(0) = ∑_{ν ≤ 0} b_A(ν) e(ντ)` is a finite sum whose coefficients are the expansion
coefficients of `g ‖_λ A` (for a quasi-period `(h, θ)`). -/
theorem weaklyHolomorphic_cusp_expansion {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)}
    {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ} (hg : WeaklyHolomorphicForm lam Γ' vg g) (A : SL(2, ℤ)) :
    ∃ (h θ : ℝ) (P : FinExpSum), 0 < h ∧ QuasiPeriodic (slashR lam g A) h θ ∧
      (∀ n : ℤ, ((n : ℝ) + θ) / h ≤ 0 →
        qperCoeff (slashR lam g A) h (((n : ℝ) + θ) / h) 1 = P.c (((n : ℝ) + θ) / h)) ∧
      CuspCondAt lam g A P := by
  obtain ⟨-, hgd, -, hcusp⟩ := hg
  obtain ⟨h, θ, hh, hper, hneg⟩ := hcusp A
  have hFd := slashR_diff (w := lam) hgd A
  obtain ⟨-, -, hsum1, hexp, -, -⟩ := qExpansion_quasiperiodic hh hFd hper
  set F := slashR lam g A with hFdef
  set ν : ℤ → ℝ := fun n ↦ ((n : ℝ) + θ) / h with hνdef
  set c : ℤ → ℂ := fun n ↦ qperCoeff F h (ν n) 1 with hcdef
  have hνinj : Function.Injective ν := by
    intro m n hmn
    simp only [hνdef] at hmn
    have : (m : ℝ) = n := by field_simp at hmn; linarith
    exact_mod_cast this
  have hνmono : ∀ m n : ℤ, m ≤ n → ν m ≤ ν n := fun m n hmn => by
    simp only [hνdef]; gcongr
  have hN : {n : ℤ | ν n ≤ 0 ∧ c n ≠ 0}.Finite := by
    refine (hneg.union (Set.Subsingleton.finite (s := {n : ℤ | ν n = 0})
      fun m hm n hn => hνinj (hm.trans hn.symm))).subset ?_
    intro n ⟨h1, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  set Nf := hN.toFinset with hNf
  let P : FinExpSum := ⟨Nf.image ν, fun x ↦ qperCoeff F h x 1, by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    exact (hN.mem_toFinset.1 hn).1⟩
  have hPc : ∀ n : ℤ, ν n ≤ 0 → c n = P.c (ν n) := by
    intro n hn
    unfold FinExpSum.c
    split_ifs with hm
    · rfl
    · by_contra hc
      exact hm (Finset.mem_image.2 ⟨n, hN.mem_toFinset.2 ⟨hn, fun h0 => hc h0⟩, rfl⟩)
  refine ⟨h, θ, P, hh, hper, hPc, ?_⟩
  -- the least positive exponent
  set n₀ : ℤ := ⌊-θ⌋ + 1 with hn₀
  have hν₀ : 0 < ν n₀ := by
    simp only [hνdef, hn₀]; push_cast
    have := Int.lt_floor_add_one (-θ)
    exact div_pos (by linarith) hh
  have hνpos : ∀ n : ℤ, 0 < ν n → ν n₀ ≤ ν n := by
    intro n hn
    apply hνmono
    simp only [hνdef] at hn
    have h1 : -θ < n := by
      have := (div_pos_iff_of_pos_right hh).1 hn; linarith
    have h2 : ⌊-θ⌋ < n := Int.floor_lt.2 h1
    omega
  obtain ⟨S1summ⟩ : ∃ _ : Summable (fun n : ℤ ↦ ‖c n‖ * Real.exp (-2 * π * ν n * 1)), True :=
    ⟨hsum1 1 one_pos, trivial⟩
  set S₁ := ∑' n : ℤ, ‖c n‖ * Real.exp (-2 * π * ν n * 1)
  refine ⟨S₁ * Real.exp (2 * π * ν n₀), 2 * π * ν n₀, 1, by positivity, le_rfl, fun τ hτ => ?_⟩
  have hτU : τ ∈ uhp := show 0 < τ.im by linarith
  set f : ℤ → ℂ := fun n ↦ c n * ee ((ν n : ℂ) * τ) with hf
  have hF : HasSum f (F τ) := (hexp τ hτU).2
  have hPev : P.eval τ = ∑ n ∈ Nf, f n := by
    unfold FinExpSum.eval
    rw [Finset.sum_image fun m _ n _ hmn => hνinj hmn]
  have hfs : Summable f := hF.summable
  have e : F τ - ∑ n ∈ Nf, f n = ∑' x : ((Nf : Set ℤ)ᶜ : Set ℤ), f x := by
    rw [← hF.tsum_eq, ← Summable.sum_add_tsum_compl (s := Nf) hfs]; ring
  show ‖F τ - P.eval τ‖ ≤ _
  rw [hPev, e]
  set b : ℤ → ℝ := fun n ↦ ‖c n‖ * Real.exp (-2 * π * ν n * 1) * Real.exp (-2 * π * ν n₀ * (τ.im - 1))
  have hb : Summable b := S1summ.mul_right _
  have hb0 : ∀ n, 0 ≤ b n := fun n => by positivity
  have hpt : ∀ x : ((Nf : Set ℤ)ᶜ : Set ℤ), ‖f x‖ ≤ b x := by
    rintro ⟨n, hn⟩
    have hn' : n ∉ Nf := hn
    by_cases hνn : 0 < ν n
    · show ‖c n * ee ((ν n : ℂ) * τ)‖ ≤ b n
      rw [norm_mul, norm_ee_mul]
      simp only [b, mul_assoc]
      gcongr
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := hνpos n hνn
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hτ)]
    · have hc0 : c n = 0 := by
        by_contra hc
        exact hn' (hN.mem_toFinset.2 ⟨le_of_not_gt hνn, hc⟩)
      show ‖c n * ee ((ν n : ℂ) * τ)‖ ≤ b n
      rw [hc0, zero_mul, norm_zero]; exact hb0 n
  have hbs : Summable (fun x : ((Nf : Set ℤ)ᶜ : Set ℤ) ↦ b x) := hb.subtype _
  have hsumm : Summable (fun x : ((Nf : Set ℤ)ᶜ : Set ℤ) ↦ ‖f x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hbs
  calc ‖∑' x : ((Nf : Set ℤ)ᶜ : Set ℤ), f x‖
      ≤ ∑' x : ((Nf : Set ℤ)ᶜ : Set ℤ), ‖f x‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' x : ((Nf : Set ℤ)ᶜ : Set ℤ), b x := hsumm.tsum_le_tsum hpt hbs
    _ ≤ ∑' n, b n := Summable.tsum_subtype_le b _ hb0 hb
    _ = S₁ * Real.exp (2 * π * ν n₀) * Real.exp (-(2 * π * ν n₀) * τ.im) := by
        rw [tsum_mul_right, mul_assoc S₁, ← Real.exp_add]
        congr 2; ring

/-! ### Proof of row 9.5.3 (`p8:lem:Fminusradial`) -/

private lemma r3_det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

private lemma r3_jAut_ne_zero (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : jAut γ τ ≠ 0 := by
  intro h
  have hτ' : 0 < τ.im := hτ
  have him := congrArg Complex.im h
  simp [jAut] at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h
    simp [jAut, hc] at hre
    have := r3_det_SL γ
    rw [show (γ 1 1 : ℂ) = 0 by exact_mod_cast hre, show (γ 1 0 : ℂ) = 0 by exact_mod_cast hc]
      at this
    simp at this
  · linarith

private lemma r3_mob_im (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    (mob γ τ).im = τ.im / Complex.normSq (jAut γ τ) := by
  have hdet : ((γ 0 0 : ℤ) : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [mob, Complex.div_im]
  simp only [jAut, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_add]
  rw [← sub_div]
  congr 1
  linear_combination τ.im * hdet

private lemma r3_mob_mem (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : mob γ τ ∈ uhp := by
  show 0 < (mob γ τ).im
  rw [r3_mob_im γ hτ]
  exact div_pos hτ (Complex.normSq_pos.2 (r3_jAut_ne_zero γ hτ))

private lemma r3_mob_mul (A B : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    mob (A * B) τ = mob A (mob B τ) ∧ jAut (A * B) τ = jAut A (mob B τ) * jAut B τ := by
  have hB := r3_jAut_ne_zero B hτ
  have hAB : jAut A (mob B τ) ≠ 0 := r3_jAut_ne_zero A (r3_mob_mem B hτ)
  have hjAB : jAut (A * B) τ ≠ 0 := r3_jAut_ne_zero (A * B) hτ
  simp only [mob, jAut] at hB hAB hjAB ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hjAB ⊢
  push_cast at hjAB ⊢
  constructor
  · rw [div_eq_div_iff hjAB hAB]
    field_simp
    ring
  · field_simp
    ring

private lemma r3_norm_cpow_negk (z : ℂ) (k : ℝ) : ‖z ^ (-(k : ℂ))‖ = ‖z‖ ^ (-k) := by
  rw [show (-(k : ℂ)) = ((-k : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

private lemma r3_mob_one (τ : ℂ) : mob 1 τ = τ := by simp [mob, jAut]

private lemma r3_rpow_exp_bound {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) :
    ∃ K : ℝ, ∀ y : ℝ, 0 < y → y ^ p * Real.exp (-b * y) ≤ K := by
  set N := ⌈p⌉₊
  refine ⟨1 + (N.factorial : ℝ) / b ^ N, fun y hy => ?_⟩
  have h1 : y ^ p ≤ 1 + y ^ N := by
    rcases le_total y 1 with hy1 | hy1
    · have := Real.rpow_le_one hy.le hy1 hp
      linarith [pow_nonneg hy.le N]
    · have := Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil p)
      rw [Real.rpow_natCast] at this
      linarith
  have h2 : y ^ N * Real.exp (-b * y) ≤ (N.factorial : ℝ) / b ^ N := by
    have h := Real.pow_div_factorial_le_exp (b * y) (mul_pos hb hy).le N
    have hbN : 0 < b ^ N := pow_pos hb N
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    rw [mul_pow, div_le_iff₀ hf] at h
    rw [le_div_iff₀ hbN]
    have hee : Real.exp (-b * y) * Real.exp (b * y) = 1 := by rw [← Real.exp_add]; simp
    calc y ^ N * Real.exp (-b * y) * b ^ N = (b ^ N * y ^ N) * Real.exp (-b * y) := by ring
      _ ≤ (Real.exp (b * y) * N.factorial) * Real.exp (-b * y) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = N.factorial := by linear_combination (N.factorial : ℝ) * hee
  have h3 : Real.exp (-b * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he := Real.exp_pos (-b * y)
  nlinarith

private lemma r3_norm_ee_mul (x : ℝ) (τ : ℂ) : ‖ee ((x : ℂ) * τ)‖ = Real.exp (-2 * π * x * τ.im) := by
  unfold ee; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma r3_ee_neg_norm (m : ℝ) (τ : ℂ) : ‖ee (-(m : ℂ) * τ)‖ = Real.exp (2 * π * m * τ.im) := by
  have := r3_norm_ee_mul (-m) τ
  push_cast at this
  rw [this]; congr 1; ring

/-- `∫_v^∞ s^{-κ} e^{-cs} ds = c^{κ-1} Γ(1-κ, cv)`. -/
private lemma r3_real_int {κ c v : ℝ} (hκ : κ < 1) (hc : 0 < c) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-κ) * Real.exp (-c * s)) (Ioi v) ∧
    ∫ s in Ioi v, s ^ (-κ) * Real.exp (-c * s) = c ^ (κ - 1) * incGamma (1 - κ) (c * v) := by
  constructor
  · have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -κ) (p := 1) (b := c) (by linarith) one_pos hc
    simp only [Real.rpow_one] at this
    exact this.mono_set (Ioi_subset_Ioi hv.le)
  · have h1 := integral_comp_mul_left_Ioi (fun x : ℝ ↦ (x / c) ^ (-κ) * Real.exp (-x)) v hc
    have e1 : ∫ s in Ioi v, (c * s / c) ^ (-κ) * Real.exp (-(c * s)) =
        ∫ s in Ioi v, s ^ (-κ) * Real.exp (-c * s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [mul_div_cancel_left₀ _ hc.ne', neg_mul]
    have e2 : ∫ x in Ioi (c * v), (x / c) ^ (-κ) * Real.exp (-x) =
        c ^ κ * incGamma (1 - κ) (c * v) := by
      unfold incGamma
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := lt_trans (mul_pos hc hv) hx
      rw [Real.div_rpow hx0.le hc.le, show 1 - κ - 1 = -κ by ring, Real.rpow_neg hc.le]
      field_simp
    rw [e1, e2, smul_eq_mul] at h1
    rw [h1, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc]
    ring_nf

/-- Bound for one term of `F⁻`. -/
private lemma r3_term_le {κ m m₀ v₁ CΓ : ℝ} (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hv₁ : 0 < v₁)
    (hΓ : ∀ x : ℝ, 4 * π * m₀ * v₁ ≤ x →
      incGamma (1 - κ) x ≤ CΓ * (x ^ (1 - κ - 1) * Real.exp (-x)))
    (b : ℂ) {τ : ℂ} (hτ : v₁ ≤ τ.im) :
    ‖-(conj b) * ((4 * π * m) ^ (κ - 1) : ℝ) * (incGamma (1 - κ) (4 * π * m * τ.im) : ℂ) *
        ee (-(m : ℂ) * τ)‖ ≤
      max CΓ 0 / (4 * π * m₀) * τ.im ^ (-κ) * (‖b‖ * Real.exp (-2 * π * m * τ.im)) := by
  have hm0 : 0 < m := lt_of_lt_of_le hm₀ hm
  have hv : 0 < τ.im := lt_of_lt_of_le hv₁ hτ
  have hx : 0 < 4 * π * m * τ.im := by positivity
  have hΓpos := (incGamma_hasDerivAt (1 - κ)).2.1 _ hx
  have hΓle := hΓ (4 * π * m * τ.im) (by gcongr)
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_conj, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg hΓpos.le, r3_ee_neg_norm]
  have h1 : (4 * π * m) ^ (κ - 1) * (4 * π * m * τ.im) ^ (1 - κ - 1) =
      (4 * π * m)⁻¹ * τ.im ^ (-κ) := by
    rw [show 1 - κ - 1 = -κ by ring, Real.mul_rpow (by positivity) hv.le, ← mul_assoc,
      ← Real.rpow_add (by positivity), show κ - 1 + -κ = -1 by ring, Real.rpow_neg_one]
  have h2 : Real.exp (-(4 * π * m * τ.im)) * Real.exp (2 * π * m * τ.im) =
      Real.exp (-2 * π * m * τ.im) := by rw [← Real.exp_add]; ring_nf
  have h3 : (4 * π * m)⁻¹ ≤ (4 * π * m₀)⁻¹ := by
    apply inv_anti₀ (by positivity); gcongr
  have hC : CΓ ≤ max CΓ 0 := le_max_left _ _
  calc ‖b‖ * (4 * π * m) ^ (κ - 1) * incGamma (1 - κ) (4 * π * m * τ.im) *
        Real.exp (2 * π * m * τ.im)
      ≤ ‖b‖ * (4 * π * m) ^ (κ - 1) * (max CΓ 0 * ((4 * π * m * τ.im) ^ (1 - κ - 1) *
          Real.exp (-(4 * π * m * τ.im)))) * Real.exp (2 * π * m * τ.im) := by
        gcongr
        exact hΓle.trans (mul_le_mul_of_nonneg_right hC (by positivity))
    _ = max CΓ 0 * ((4 * π * m) ^ (κ - 1) * (4 * π * m * τ.im) ^ (1 - κ - 1)) * ‖b‖ *
          (Real.exp (-(4 * π * m * τ.im)) * Real.exp (2 * π * m * τ.im)) := by ring
    _ = max CΓ 0 * (4 * π * m)⁻¹ * τ.im ^ (-κ) * (‖b‖ * Real.exp (-2 * π * m * τ.im)) := by
        rw [h1, h2]; ring
    _ ≤ max CΓ 0 * (4 * π * m₀)⁻¹ * τ.im ^ (-κ) * (‖b‖ * Real.exp (-2 * π * m * τ.im)) := by
        gcongr
    _ = _ := by rw [div_eq_mul_inv]


private lemma r3_conj_ee (m u v s : ℝ) :
    conj (ee ((m : ℂ) * ((u : ℂ) + ((2 * s - v : ℝ) : ℂ) * I))) =
      ee (-(m : ℂ) * ((u : ℂ) + (v : ℂ) * I)) * ((Real.exp (-(4 * π * m) * s) : ℝ) : ℂ) := by
  unfold ee
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

private lemma r3_cusp_matrix (r : ℚ) : ∃ A : SL(2, ℤ), A 0 0 = r.num ∧ A 1 0 = r.den := by
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd r.num.natAbs ((r.den : ℤ)).natAbs = 1
    rw [Int.natAbs_natCast]; exact r.reduced
  obtain ⟨u, w, huw⟩ := hcop
  refine ⟨⟨!![r.num, -w; (r.den : ℤ), u], ?_⟩, rfl, rfl⟩
  rw [Matrix.det_fin_two_of]; linear_combination huw

/-- Near a rational cusp `r = A∞`: `|G(r + iy)| = (den·y)^{-w} |G ‖_w A (z)|` with
`Im z = 1/(den² y)`. -/
private lemma r3_near_rational {w : ℝ} (G : ℂ → ℂ) {r : ℚ} {A : SL(2, ℤ)} (hA0 : A 0 0 = r.num)
    (hA1 : A 1 0 = r.den) {y : ℝ} (hy : 0 < y) :
    (mob A⁻¹ ((r : ℂ) + (y : ℂ) * I)).im = 1 / ((r.den : ℝ) ^ 2 * y) ∧
    ‖G ((r : ℂ) + (y : ℂ) * I)‖ =
      ((r.den : ℝ) * y) ^ (-w) * ‖slashR w G A (mob A⁻¹ ((r : ℂ) + (y : ℂ) * I))‖ := by
  set τ : ℂ := (r : ℂ) + (y : ℂ) * I with hτdef
  have hτ : τ ∈ uhp := show 0 < τ.im by simp [τ, hy]
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hinv0 : (A⁻¹ : SL(2, ℤ)) 1 0 = -A 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hinv1 : (A⁻¹ : SL(2, ℤ)) 1 1 = A 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hj : jAut A⁻¹ τ = -((r.den : ℝ) * y : ℝ) * I := by
    unfold jAut
    rw [hinv0, hinv1, hA0, hA1, hτdef, Rat.cast_def]
    have hd : ((r.den : ℤ) : ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
    push_cast
    field_simp
    ring
  have hjn : ‖jAut A⁻¹ τ‖ = (r.den : ℝ) * y := by
    rw [hj, norm_mul, norm_neg, Complex.norm_real, norm_I, mul_one, Real.norm_of_nonneg
      (by positivity)]
  have hz : (mob A⁻¹ τ).im = 1 / ((r.den : ℝ) ^ 2 * y) := by
    rw [r3_mob_im _ hτ, Complex.normSq_eq_norm_sq, hjn]
    have : τ.im = y := by simp [τ]
    rw [this]; field_simp
  refine ⟨hz, ?_⟩
  have hmm := r3_mob_mul A A⁻¹ hτ
  rw [mul_inv_cancel, r3_mob_one] at hmm
  have hj1 : jAut (1 : SL(2, ℤ)) τ = 1 := by simp [jAut]
  rw [hj1] at hmm
  have hjA : ‖jAut A (mob A⁻¹ τ)‖ = 1 / ((r.den : ℝ) * y) := by
    have := congrArg norm hmm.2
    rw [norm_one, norm_mul, hjn] at this
    field_simp; linarith
  unfold slashR
  rw [← hmm.1, norm_mul, r3_norm_cpow_negk, hjA, ← mul_assoc, one_div, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_neg (by positivity),
    ← Real.rpow_add (by positivity)]
  simp

/-! ### Row 9.5.3: the non-holomorphic part is radially bounded (`p8:lem:Fminusradial`) -/

/-- **Lemma 9.5.3** (`p8:lem:Fminusradial`). Let `κ = k2/2 ≤ 1/2`, `Γ` of finite index,
`F ∈ H_κ(Γ, λ)`, `S = ξ_κ F`, and `(h, θ)` (`θ ∈ [0, 1)`) a quasi-period of `F` at `∞`. Then
`F⁻(u + iv) = -∫_v^∞ s^{-κ} \overline{S(u + i(2s - v))} ds` (absolutely convergent), where `F⁻` is
the non-holomorphic part of row 9.2.12 at `∞`:
`F⁻ = ∑_n -\overline{b(n)} (4π m_n)^{κ-1} Γ(1-κ, 4π m_n v) e(-m_n τ)`,
`m_n = (n + 1 - θ)/h`, `b(n)` the expansion coefficients of `S`; and `F⁻` is radially bounded at
every rational number. -/
theorem nonholomorphic_part_radially_bounded {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ lam) {h θ : ℝ} (hh : 0 < h) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hper : QuasiPeriodic F h θ) :
    let κ : ℝ := (k2 : ℝ) / 2
    let S : ℂ → ℂ := xiOperator κ F
    let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / h
    let Fm : ℂ → ℂ := fun τ ↦
      -∫ s in Ioi τ.im, ((s ^ (-κ) : ℝ) : ℂ) * conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))
    (∀ τ ∈ uhp, IntegrableOn (fun s : ℝ ↦
      ((s ^ (-κ) : ℝ) : ℂ) * conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))) (Ioi τ.im)) ∧
    (∃ b : ℕ → ℂ, (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee ((m n : ℂ) * τ)) (S τ)) ∧
      ∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
        (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)) (Fm τ)) ∧
    (∀ r : ℚ, RadiallyBoundedAt Fm r) := by
  intro κ S m Fm
  have hκ : κ ≤ 1 / 2 := by
    show (k2 : ℝ) / 2 ≤ 1 / 2
    have : (k2 : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith
  obtain ⟨hSd, -, ⟨b, hbexp, hbsum⟩, hdecay⟩ :=
    harmonic_shadow_data (by omega) hΓ hF hh hθ0 hper
  have hm₀ : 0 < (1 - θ) / h := div_pos (by linarith) hh
  have hmm₀ : ∀ k : ℕ, (1 - θ) / h ≤ m k := fun k => by
    simp only [m]; gcongr; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hmpos : ∀ k : ℕ, 0 < m k := fun k => lt_of_lt_of_le hm₀ (hmm₀ k)
  have hSc : ContinuousOn S uhp := hSd.continuousOn
  -- points of the integration path
  have hz : ∀ τ : ℂ, 0 < τ.im → ∀ s : ℝ, τ.im < s →
      (τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I ∈ uhp := by
    intro τ hτ s hs
    show 0 < ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I).im
    simp; linarith
  -- the pieces of the integrand
  set Fn : ℂ → ℕ → ℝ → ℂ := fun τ n s ↦ conj (b n) * ee (-(m n : ℂ) * τ) *
    ((s ^ (-κ) * Real.exp (-(4 * π * m n) * s) : ℝ) : ℂ) with hFn
  have hsumF : ∀ τ ∈ uhp, ∀ s : ℝ, τ.im < s →
      ∑' n, Fn τ n s = ((s ^ (-κ) : ℝ) : ℂ) *
        conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I)) := by
    intro τ hτ s hs
    have hS' : S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I) = ∑' n, b n *
        ee (((((n : ℝ) + 1 - θ) / h : ℝ) : ℂ) * ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I)) :=
      (hbexp _ (hz τ hτ s hs)).tsum_eq.symm
    rw [hS', Complex.conj_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hFn]
    rw [map_mul, r3_conj_ee, Complex.re_add_im]
    simp only [m]
    push_cast; ring
  have hFnint : ∀ τ ∈ uhp, ∀ n, IntegrableOn (Fn τ n) (Ioi τ.im) := by
    intro τ hτ n
    have := (r3_real_int (κ := κ) (by linarith) (by have := hmpos n; positivity : 0 < 4 * π * m n)
      (show 0 < τ.im from hτ)).1
    exact (this.ofReal).const_mul _
  have hFnval : ∀ τ ∈ uhp, ∀ n, ∫ s in Ioi τ.im, Fn τ n s =
      conj (b n) * ee (-(m n : ℂ) * τ) *
        (((4 * π * m n) ^ (κ - 1) * incGamma (1 - κ) (4 * π * m n * τ.im) : ℝ) : ℂ) := by
    intro τ hτ n
    have := (r3_real_int (κ := κ) (by linarith) (by have := hmpos n; positivity : 0 < 4 * π * m n)
      (show 0 < τ.im from hτ)).2
    simp only [hFn]
    rw [integral_const_mul, integral_complex_ofReal, this]
  have hFnnorm : ∀ τ ∈ uhp, ∀ n, ∫ s in Ioi τ.im, ‖Fn τ n s‖ =
      ‖-(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
        (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)‖ := by
    intro τ hτ n
    have hτ' : 0 < τ.im := hτ
    have hX : 0 < 4 * π * m n := by have := hmpos n; positivity
    have := (r3_real_int (κ := κ) (by linarith) hX hτ').2
    have hΓ := (incGamma_hasDerivAt (1 - κ)).2.1 _ (mul_pos hX hτ')
    have e : ∀ s ∈ Ioi τ.im, ‖Fn τ n s‖ = ‖b n‖ * Real.exp (2 * π * m n * τ.im) *
        (s ^ (-κ) * Real.exp (-(4 * π * m n) * s)) := by
      intro s hs
      have hs0 : 0 < s := lt_trans hτ' hs
      simp only [hFn]
      rw [norm_mul, norm_mul, Complex.norm_conj, r3_ee_neg_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, this,
      norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_conj, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hX.le _),
      Real.norm_of_nonneg hΓ.le, r3_ee_neg_norm]
    ring
  -- summability of the norms of the terms
  have hTsum : ∀ τ ∈ uhp, Summable (fun n ↦ ‖-(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
      (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)‖) := by
    intro τ hτ
    have hv : 0 < τ.im := hτ
    obtain ⟨CΓ, hCΓ⟩ := incGamma_le (1 - κ) (x₀ := 4 * π * ((1 - θ) / h) * τ.im) (by positivity)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => r3_term_le hm₀ (hmm₀ n) hv hCΓ (b n) le_rfl)
      ((hbsum τ.im hv).mul_left _)
  refine ⟨fun τ hτ => ?_, ⟨b, hbexp, fun τ hτ => ?_⟩, ?_⟩
  · -- integrability
    have hv : 0 < τ.im := hτ
    set G := ∑' n, ‖b n‖ * Real.exp (-2 * π * m n * τ.im)
    have hint := (r3_real_int (κ := κ) (c := 4 * π * ((1 - θ) / h)) (by linarith)
      (by positivity) hv).1
    refine (hint.const_mul (G * Real.exp (4 * π * ((1 - θ) / h) * τ.im))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp_continuousOn fun s hs =>
          (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans hv hs).ne')).continuousWithinAt
      · exact Complex.continuous_conj.comp_continuousOn
          (hSc.comp (by fun_prop) fun s hs => hz τ hv s hs)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have hs' : τ.im < s := hs
      have hs0 : 0 < s := lt_trans hv hs
      set z := (τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I
      have hzi : z.im = 2 * s - τ.im := by simp [z]
      have hSz : ‖S z‖ ≤ G * Real.exp (-(4 * π * ((1 - θ) / h)) * (s - τ.im)) := by
        have hz' := hbexp z (hz τ hv s hs)
        have hsn : Summable (fun n ↦ ‖b n * ee ((m n : ℂ) * z)‖) := by
          refine (hbsum z.im (by rw [hzi]; linarith)).congr fun n => ?_
          rw [norm_mul, r3_norm_ee_mul]
        have hS' : S z = ∑' n, b n * ee (((((n : ℝ) + 1 - θ) / h : ℝ) : ℂ) * z) := hz'.tsum_eq.symm
        rw [hS']
        refine (norm_tsum_le_tsum_norm hsn).trans ?_
        rw [← tsum_mul_right]
        refine hsn.tsum_le_tsum (fun n => ?_) ((hbsum τ.im hv).mul_right _)
        rw [norm_mul, r3_norm_ee_mul, hzi, mul_assoc (‖b n‖) (Real.exp _) (Real.exp _),
          ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have := hmm₀ n
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hs'.le)]
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc s ^ (-κ) * ‖S z‖ ≤ s ^ (-κ) * (G * Real.exp (-(4 * π * ((1 - θ) / h)) * (s - τ.im))) :=
            mul_le_mul_of_nonneg_left hSz (by positivity)
        _ = _ := by
            rw [show -(4 * π * ((1 - θ) / h)) * (s - τ.im) =
              4 * π * ((1 - θ) / h) * τ.im + -(4 * π * ((1 - θ) / h)) * s by ring, Real.exp_add]
            ring
  · -- the series for `F⁻`
    have hsum := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi τ.im))
      (F := Fn τ) (hFnint τ hτ) ((hTsum τ hτ).congr fun n => (hFnnorm τ hτ n).symm)
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hsumF τ hτ s hs)] at hsum
    have := hsum.neg
    convert this using 1
    funext n
    rw [hFnval τ hτ n]
    push_cast; ring
  · -- radial boundedness
    intro r
    obtain ⟨A, hA0, hA1⟩ := r3_cusp_matrix r
    obtain ⟨C, β, hC, hβ, hdec⟩ := hdecay A
    set den : ℝ := (r.den : ℝ) with hdendef
    have hden : 0 < den := Nat.cast_pos.2 r.pos
    set w : ℝ := 2 - (k2 : ℝ) / 2 with hwdef
    have hκw : κ + w = 2 := by simp only [κ, w]; ring
    have hw : 0 < w := by have : κ ≤ 1 / 2 := hκ; linarith
    set sst : ℝ := 1 / den ^ 2 with hsst
    have hsst0 : 0 < sst := by positivity
    set c : ℝ := 2 * π * ((1 - θ) / h) with hc
    have hc0 : 0 < c := by positivity
    -- near the cusp
    have hnear : ∀ y : ℝ, 0 < y → y ≤ 2 * sst → ‖S ((r : ℂ) + (y : ℂ) * I)‖ ≤
        (den * y) ^ (-w) * (C * Real.exp (-β * (1 / (den ^ 2 * y)))) := by
      intro y hy hys
      obtain ⟨hzim, heq⟩ := r3_near_rational (w := w) S hA0 hA1 hy
      rw [heq]
      have hz12 : 1 / 2 ≤ (mob A⁻¹ ((r : ℂ) + (y : ℂ) * I)).im := by
        rw [hzim]
        rw [hsst] at hys
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : den ^ 2 * y ≤ 2 := by
          have := mul_le_mul_of_nonneg_left hys (by positivity : (0 : ℝ) ≤ den ^ 2)
          rwa [show den ^ 2 * (2 * (1 / den ^ 2)) = 2 by field_simp] at this
        linarith
      have := hdec _ hz12
      rw [hzim] at this
      exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg (by positivity) _)
    -- away from the cusp
    set Gs := ∑' n, ‖b n‖ * Real.exp (-2 * π * m n * sst)
    have hfar : ∀ y : ℝ, sst ≤ y → ‖S ((r : ℂ) + (y : ℂ) * I)‖ ≤ Gs * Real.exp (-c * (y - sst)) := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le hsst0 hy
      set z := (r : ℂ) + (y : ℂ) * I
      have hzi : z.im = y := by simp [z]
      have hzU : z ∈ uhp := show 0 < z.im by rw [hzi]; exact hy0
      have hsn : Summable (fun n ↦ ‖b n * ee ((m n : ℂ) * z)‖) := by
        refine (hbsum z.im (by rw [hzi]; exact hy0)).congr fun n => ?_
        rw [norm_mul, r3_norm_ee_mul]
      have hS' : S z = ∑' n, b n * ee (((((n : ℝ) + 1 - θ) / h : ℝ) : ℂ) * z) :=
        (hbexp z hzU).tsum_eq.symm
      rw [hS']
      refine (norm_tsum_le_tsum_norm hsn).trans ?_
      rw [← tsum_mul_right]
      refine hsn.tsum_le_tsum (fun n => ?_) ((hbsum sst hsst0).mul_right _)
      rw [norm_mul, r3_norm_ee_mul, hzi, mul_assoc (‖b n‖) (Real.exp _) (Real.exp _),
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := hmm₀ n
      simp only [hc]
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hy)]
    -- the bound `s^{-2} e^{-β'/s} ≤ K₁`
    obtain ⟨K₁, hK₁⟩ := r3_rpow_exp_bound (p := 2) (b := β / (2 * den ^ 2)) (by norm_num)
      (by positivity)
    set Ka := C * den ^ (-w) * max K₁ 0 * Real.exp (c * sst)
    set Kb := Gs * Real.exp (c * sst)
    have hGs : 0 ≤ Gs := tsum_nonneg fun _ => by positivity
    set ψ : ℝ → ℝ := fun s ↦ Ka * Real.exp (-c * s) + Kb * (s ^ (-κ) * Real.exp (-c * s))
    have hψint : IntegrableOn ψ (Ioi 0) := by
      have h1 := (exp_neg_integrableOn_Ioi 0 hc0).const_mul Ka
      have h2 := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -κ) (p := 1) (b := c)
        (by linarith) one_pos hc0).const_mul Kb
      simp only [Real.rpow_one] at h2
      exact h1.add h2
    have hKa : 0 ≤ Ka := by positivity
    have hKb : 0 ≤ Kb := mul_nonneg hGs (Real.exp_pos _).le
    have hψ0 : ∀ s, 0 < s → 0 ≤ ψ s := fun s hs =>
      add_nonneg (mul_nonneg hKa (Real.exp_pos _).le)
        (mul_nonneg hKb (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le))
    refine ⟨∫ s in Ioi 0, ψ s, sst, hsst0, fun t ht0 htt => ?_⟩
    set τ : ℂ := ((r : ℝ) : ℂ) + (t : ℂ) * I with hτdef
    have hre : τ.re = r := by simp [τ]
    have him : τ.im = t := by simp [τ]
    have hpt : ∀ s ∈ Ioi t, ‖((s ^ (-κ) : ℝ) : ℂ) *
        conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))‖ ≤ ψ s := by
      intro s hs
      have hs' : t < s := hs
      have hs0 : 0 < s := lt_trans ht0 hs'
      rw [hre, him, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      have hy : (((r : ℝ) : ℂ) + ((2 * s - t : ℝ) : ℂ) * I) = (r : ℂ) + ((2 * s - t : ℝ) : ℂ) * I := by
        push_cast; rfl
      rw [hy]
      have hψa : 0 ≤ Kb * (s ^ (-κ) * Real.exp (-c * s)) :=
        mul_nonneg hKb (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_pos _).le)
      have hψb : 0 ≤ Ka * Real.exp (-c * s) := mul_nonneg hKa (Real.exp_pos _).le
      rcases le_or_gt s sst with hss | hss
      · -- near the cusp
        have hyp : 0 < 2 * s - t := by linarith
        have h1 := hnear (2 * s - t) hyp (by linarith)
        have e1 : (den * (2 * s - t)) ^ (-w) ≤ (den * s) ^ (-w) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [mul_pos hden (sub_pos.2 hs')])
            (by linarith)
        have e2 : Real.exp (-β * (1 / (den ^ 2 * (2 * s - t)))) ≤
            Real.exp (-(β / (2 * den ^ 2)) * (1 / s)) := by
          apply Real.exp_le_exp.2
          rw [neg_mul, neg_mul, neg_le_neg_iff, mul_one_div, mul_one_div, div_div]
          exact div_le_div_of_nonneg_left hβ.le (by positivity)
            (by linarith [mul_pos (pow_pos hden 2) ht0])
        have e3 : s ^ (-κ) * (den * s) ^ (-w) = den ^ (-w) * (1 / s) ^ (2 : ℝ) := by
          rw [Real.mul_rpow hden.le hs0.le, one_div, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le,
            show -(2 : ℝ) = -κ + -w by linarith]
          rw [Real.rpow_add hs0]; ring
        have hK := hK₁ (1 / s) (by positivity)
        have e4 : Real.exp (c * sst) * Real.exp (-c * s) ≥ 1 := by
          rw [← Real.exp_add]; apply Real.one_le_exp
          linarith [mul_nonneg hc0.le (sub_nonneg.2 hss)]
        calc s ^ (-κ) * ‖S ((r : ℂ) + ((2 * s - t : ℝ) : ℂ) * I)‖
            ≤ s ^ (-κ) * ((den * (2 * s - t)) ^ (-w) *
                (C * Real.exp (-β * (1 / (den ^ 2 * (2 * s - t)))))) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs0.le _)
          _ ≤ s ^ (-κ) * ((den * s) ^ (-w) * (C * Real.exp (-(β / (2 * den ^ 2)) * (1 / s)))) := by
              gcongr
          _ = C * den ^ (-w) * ((1 / s) ^ (2 : ℝ) * Real.exp (-(β / (2 * den ^ 2)) * (1 / s))) := by
              rw [← mul_assoc, e3]; ring
          _ ≤ C * den ^ (-w) * max K₁ 0 := by
              gcongr; exact hK.trans (le_max_left _ _)
          _ ≤ C * den ^ (-w) * max K₁ 0 * (Real.exp (c * sst) * Real.exp (-c * s)) := by
              have : 0 ≤ C * den ^ (-w) * max K₁ 0 := by positivity
              nlinarith
          _ = Ka * Real.exp (-c * s) := by ring
          _ ≤ ψ s := by simp only [ψ]; linarith
      · -- away from the cusp
        have h1 := hfar (2 * s - t) (by linarith)
        have e1 : Real.exp (-c * (2 * s - t - sst)) ≤ Real.exp (c * sst) * Real.exp (-c * s) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.2
          linarith [mul_pos hc0 (sub_pos.2 hs')]
        calc s ^ (-κ) * ‖S ((r : ℂ) + ((2 * s - t : ℝ) : ℂ) * I)‖
            ≤ s ^ (-κ) * (Gs * Real.exp (-c * (2 * s - t - sst))) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs0.le _)
          _ ≤ s ^ (-κ) * (Gs * (Real.exp (c * sst) * Real.exp (-c * s))) := by gcongr
          _ = Kb * (s ^ (-κ) * Real.exp (-c * s)) := by ring
          _ ≤ ψ s := by simp only [ψ]; linarith
    have hFm : ‖Fm τ‖ ≤ ∫ s in Ioi t, ψ s := by
      show ‖-∫ s in Ioi τ.im, ((s ^ (-κ) : ℝ) : ℂ) *
        conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))‖ ≤ _
      rw [norm_neg, him]
      refine norm_integral_le_of_norm_le (hψint.mono_set (Ioi_subset_Ioi ht0.le)) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have := hpt s hs
      rwa [him] at this
    have hmono : ∫ s in Ioi t, ψ s ≤ ∫ s in Ioi 0, ψ s :=
      setIntegral_mono_set hψint
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => hψ0 s hs))
        (Filter.Eventually.of_forall (Ioi_subset_Ioi ht0.le))
    exact hFm.trans hmono

private lemma conjT_entries (A : SL(2, ℤ)) (m : ℤ) :
    (A * ModularGroup.T ^ m * A⁻¹) 0 0 = 1 - A 0 0 * A 1 0 * m ∧
    (A * ModularGroup.T ^ m * A⁻¹) 0 1 = A 0 0 ^ 2 * m ∧
    (A * ModularGroup.T ^ m * A⁻¹) 1 0 = -(A 1 0 ^ 2 * m) ∧
    (A * ModularGroup.T ^ m * A⁻¹) 1 1 = 1 + A 0 0 * A 1 0 * m := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.prop; rw [Matrix.det_fin_two] at this; exact this
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    ModularGroup.coe_T_zpow, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  exact ⟨by linear_combination hdet, by ring, by ring, by linear_combination hdet⟩

private lemma conjT_pow (A : SL(2, ℤ)) (n k : ℤ) :
    (A * ModularGroup.T ^ n * A⁻¹) ^ k = A * ModularGroup.T ^ (n * k) * A⁻¹ := by
  rw [conj_zpow, ← zpow_mul]

/-- Pigeonhole: some `A Tⁿ A⁻¹`, `n ≥ 1`, lies in `Γ`. -/
private lemma exists_conjT_mem {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) (A : SL(2, ℤ)) :
    ∃ n : ℕ, 1 ≤ n ∧ A * ModularGroup.T ^ (n : ℤ) * A⁻¹ ∈ Γ := by
  haveI : Finite (SL(2, ℤ) ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  let f : ℕ → SL(2, ℤ) ⧸ Γ := fun k => (A * ModularGroup.T ^ (k : ℤ) * A⁻¹ : SL(2, ℤ))
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hmem := QuotientGroup.eq.1 h
  have e : (A * ModularGroup.T ^ (i : ℤ) * A⁻¹)⁻¹ * (A * ModularGroup.T ^ (j : ℤ) * A⁻¹) =
      A * ModularGroup.T ^ ((j : ℤ) - i) * A⁻¹ := by
    rw [zpow_sub]; group
  rw [e] at hmem
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    have : ((j - i : ℕ) : ℤ) = (j : ℤ) - i := by omega
    rw [this]; exact hmem
  · refine ⟨i - j, by omega, ?_⟩
    have : ((i - j : ℕ) : ℤ) = -((j : ℤ) - i) := by omega
    rw [this, show A * ModularGroup.T ^ (-((j : ℤ) - i)) * A⁻¹ =
      (A * ModularGroup.T ^ ((j : ℤ) - i) * A⁻¹)⁻¹ by rw [zpow_neg]; group]
    exact Γ.inv_mem hmem

private lemma inv_lin_tendsto {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    Tendsto (fun k : ℤ => (β + α * (k : ℝ))⁻¹) (atTop ⊔ atBot) (𝓝 0) := by
  have hT := tendsto_intCast_atTop_atTop (R := ℝ)
  have hB : Tendsto (fun k : ℤ => (k : ℝ)) atBot atBot := tendsto_intCast_atBot_iff.2 tendsto_id
  refine Tendsto.sup ?_ ?_
  · rcases lt_or_gt_of_ne hα with h | h
    · exact tendsto_inv_atBot_zero.comp (tendsto_atBot_add_const_left _ β (hT.const_mul_atTop_of_neg h))

    · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ β (hT.const_mul_atTop h))
  · rcases lt_or_gt_of_ne hα with h | h
    · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ β (hB.const_mul_atBot_of_neg h))
    · exact tendsto_inv_atBot_zero.comp (tendsto_atBot_add_const_left _ β (hB.const_mul_atBot h))


private lemma lin_ne_eventually {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ∀ᶠ k : ℤ in atTop ⊔ atBot, β + α * (k : ℝ) ≠ 0 := by
  rw [sup_comm, ← Int.cofinite_eq]
  have : {k : ℤ | ¬(β + α * (k : ℝ) ≠ 0)}.Subsingleton := by
    intro k hk l hl
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hk hl
    have : (k : ℝ) = l := mul_left_cancel₀ hα (by linarith)
    exact_mod_cast this
  exact (Set.Subsingleton.finite this).eventually_cofinite_notMem.mono fun k hk => by simpa using hk



private lemma conjT_iter_entries (A : SL(2, ℤ)) (n k : ℤ) :
    ((((A * ModularGroup.T ^ n * A⁻¹) ^ k) 0 0 : ℤ) : ℝ) = 1 - A 0 0 * A 1 0 * (n * k) ∧
    ((((A * ModularGroup.T ^ n * A⁻¹) ^ k) 0 1 : ℤ) : ℝ) = A 0 0 ^ 2 * (n * k) ∧
    ((((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 0 : ℤ) : ℝ) = -(A 1 0 ^ 2 * (n * k)) ∧
    ((((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 1 : ℤ) : ℝ) = 1 + A 0 0 * A 1 0 * (n * k) := by
  rw [conjT_pow]
  obtain ⟨h1, h2, h3, h4⟩ := conjT_entries A (n * k)
  rw [h1, h2, h3, h4]; push_cast; exact ⟨rfl, rfl, rfl, rfl⟩

private lemma mob_iter_tendsto (A : SL(2, ℤ)) (hc : (A 1 0 : ℝ) ≠ 0) {n : ℤ} (hn : n ≠ 0) {y : ℝ}
    (hy : y ≠ (A 0 0 : ℝ) / (A 1 0 : ℝ)) :
    (∀ᶠ k : ℤ in atTop ⊔ atBot,
      (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 0 : ℝ) * y +
        (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 1 : ℝ) ≠ 0) ∧
    Tendsto (fun k : ℤ ↦ mobReal ((A * ModularGroup.T ^ n * A⁻¹) ^ k) y)
      (atTop ⊔ atBot) (𝓝 ((A 0 0 : ℝ) / (A 1 0 : ℝ))) := by
  set a : ℝ := ((A 0 0 : ℤ) : ℝ)
  set c : ℝ := ((A 1 0 : ℤ) : ℝ)
  have hay : a - c * y ≠ 0 := by
    intro h; apply hy; field_simp; linarith
  have hα : c * n * (a - c * y) ≠ 0 := mul_ne_zero (mul_ne_zero hc (by exact_mod_cast hn)) hay
  have hev := lin_ne_eventually hα 1
  have hden : ∀ k : ℤ, (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 0 : ℝ) * y +
      (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 1 : ℝ) = 1 + c * n * (a - c * y) * k := by
    intro k
    obtain ⟨-, -, h3, h4⟩ := conjT_iter_entries A n k
    rw [h3, h4]; ring
  refine ⟨hev.mono fun k hk => by rw [hden]; exact hk, ?_⟩
  have hlim : Tendsto (fun k : ℤ ↦ a / c + (c * y - a) / c * (1 + c * n * (a - c * y) * k)⁻¹)
      (atTop ⊔ atBot) (𝓝 (a / c)) := by
    simpa using (tendsto_const_nhds (x := a / c)).add
      ((tendsto_const_nhds (x := (c * y - a) / c)).mul (inv_lin_tendsto hα 1))
  refine hlim.congr' (hev.mono fun k hk => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := conjT_iter_entries A n k
  beta_reduce
  unfold mobReal
  simp only [h1, h2, h3, h4]
  have hk' : 1 + c * n * (a - c * y) * k ≠ 0 := hk
  have hd : -(c ^ 2 * (n * k)) * y + (1 + a * c * (n * k)) = 1 + c * n * (a - c * y) * k := by ring
  rw [hd]
  field_simp
  ring

private lemma ratio_iter_tendsto (A : SL(2, ℤ)) (hc : (A 1 0 : ℝ) ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    (∀ᶠ k : ℤ in atTop ⊔ atBot, (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 0 : ℝ) ≠ 0) ∧
    Tendsto (fun k : ℤ ↦ (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 0 0 : ℝ) /
      (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 0 : ℝ)) (atTop ⊔ atBot)
      (𝓝 ((A 0 0 : ℝ) / (A 1 0 : ℝ))) := by
  set a : ℝ := ((A 0 0 : ℤ) : ℝ)
  set c : ℝ := ((A 1 0 : ℤ) : ℝ)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hev := lin_ne_eventually hn' 0
  have h10 : ∀ k : ℤ, (((A * ModularGroup.T ^ n * A⁻¹) ^ k) 1 0 : ℝ) = -(c ^ 2) * (0 + (n : ℝ) * (k : ℝ)) := by
    intro k; obtain ⟨-, -, h3, -⟩ := conjT_iter_entries A n k; rw [h3]; ring
  refine ⟨hev.mono fun k hk => by rw [h10]; exact mul_ne_zero (by simpa using hc) hk, ?_⟩
  have hlim : Tendsto (fun k : ℤ ↦ a / c + (-1 / c ^ 2) * (0 + (n : ℝ) * (k : ℝ))⁻¹) (atTop ⊔ atBot)
      (𝓝 (a / c)) := by
    simpa using (tendsto_const_nhds (x := a / c)).add
      ((tendsto_const_nhds (x := -1 / c ^ 2)).mul (inv_lin_tendsto hn' 0))
  refine hlim.congr' (hev.mono fun k hk => ?_)
  obtain ⟨h1, -, -, -⟩ := conjT_iter_entries A n k
  beta_reduce
  simp only [h1, h10]
  have hk' : (0 : ℝ) + n * k ≠ 0 := hk
  field_simp
  ring

/-! ### Row 9.5.4: a subgroup of finite index acting on the rational points (`p8:lem:orbits`) -/

/-- **Lemma 9.5.4** (`p8:lem:orbits`). Let `Γ` have finite index.
(a) For every `ρ ∈ ℚ` there is `π_ρ = A Tⁿ A⁻¹ ∈ Γ̂` with `A∞ = ρ`, `n ≥ 1`; it fixes `ρ`, and
`π_ρ^k y → ρ` as `k → ±∞` for every `y ∈ (ℝ ∪ {∞}) \ {ρ}`;
(b) every orbit `Γ̂ x`, `x ∈ ℚ ∪ {∞}`, meets every non-empty open interval. -/
theorem finiteIndex_orbit_dense {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) :
    (∀ ρ : ℚ, ∃ (A : SL(2, ℤ)) (n : ℕ), 1 ≤ n ∧ (A 1 0 : ℝ) ≠ 0 ∧
      (A 0 0 : ℝ) / (A 1 0 : ℝ) = ρ ∧
      A * ModularGroup.T ^ (n : ℤ) * A⁻¹ ∈ hatGamma Γ ∧
      mobReal (A * ModularGroup.T ^ (n : ℤ) * A⁻¹) ρ = ρ ∧
      (∀ y : ℝ, y ≠ ρ →
        Tendsto (fun k : ℤ ↦ mobReal ((A * ModularGroup.T ^ (n : ℤ) * A⁻¹) ^ k) y)
          (atTop ⊔ atBot) (𝓝 (ρ : ℝ))) ∧
      Tendsto (fun k : ℤ ↦ (((A * ModularGroup.T ^ (n : ℤ) * A⁻¹) ^ k) 0 0 : ℝ) /
          (((A * ModularGroup.T ^ (n : ℤ) * A⁻¹) ^ k) 1 0 : ℝ))
        (atTop ⊔ atBot) (𝓝 (ρ : ℝ))) ∧
    (∀ (x : ℚ) {a b : ℝ}, a < b → ∃ g ∈ hatGamma Γ,
      (g 1 0 : ℝ) * x + (g 1 1 : ℝ) ≠ 0 ∧ mobReal g x ∈ Ioo a b) ∧
    (∀ {a b : ℝ}, a < b → ∃ g ∈ hatGamma Γ,
      (g 1 0 : ℝ) ≠ 0 ∧ (g 0 0 : ℝ) / (g 1 0 : ℝ) ∈ Ioo a b) := by
  -- for each rational, a matrix `A` with `A∞ = ρ` and a parabolic element `A Tⁿ A⁻¹ ∈ Γ`
  have hA : ∀ ρ : ℚ, ∃ A : SL(2, ℤ), (A 1 0 : ℝ) ≠ 0 ∧ (A 0 0 : ℝ) / (A 1 0 : ℝ) = ρ := by
    intro ρ
    have hg : Int.gcd ρ.num ρ.den = 1 := ρ.reduced
    have hb := Int.gcd_eq_gcd_ab ρ.num ρ.den
    rw [hg] at hb
    refine ⟨⟨!![ρ.num, -Int.gcdB ρ.num ρ.den; ρ.den, Int.gcdA ρ.num ρ.den], ?_⟩, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; push_cast at hb ⊢; linarith
    · simp [ρ.den_nz]
    · simp [Rat.cast_def]
  refine ⟨fun ρ => ?_, fun x {a b} hab => ?_, fun {a b} hab => ?_⟩
  · obtain ⟨A, hc, hρ⟩ := hA ρ
    obtain ⟨n, hn, hmem⟩ := exists_conjT_mem hΓ A
    have hn0 : (n : ℤ) ≠ 0 := by omega
    refine ⟨A, n, hn, hc, hρ, Or.inl hmem, ?_, fun y hy => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := conjT_iter_entries A n 1
      simp only [zpow_one] at h1 h2 h3 h4
      unfold mobReal
      rw [h1, h2, h3, h4, ← hρ]
      field_simp
      ring
    · rw [← hρ] at hy ⊢
      exact (mob_iter_tendsto A hc hn0 hy).2
    · rw [← hρ]; exact (ratio_iter_tendsto A hc hn0).2
  · -- a rational `ρ ∈ (a, b)` different from `x`
    obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_rat_btwn hab
    obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_rat_btwn hr₁b
    have hne : (r₁ : ℝ) ≠ r₂ := ne_of_lt hr₂a
    obtain ⟨ρ, hρab, hρx⟩ : ∃ ρ : ℚ, (ρ : ℝ) ∈ Ioo a b ∧ (x : ℝ) ≠ ρ := by
      by_cases h : (x : ℝ) = r₁
      · exact ⟨r₂, ⟨by linarith, hr₂b⟩, by rw [h]; exact hne⟩
      · exact ⟨r₁, ⟨hr₁a, by linarith⟩, h⟩
    obtain ⟨A, hc, hρ⟩ := hA ρ
    obtain ⟨n, hn, hmem⟩ := exists_conjT_mem hΓ A
    have hn0 : (n : ℤ) ≠ 0 := by omega
    rw [← hρ] at hρab hρx
    obtain ⟨hd, ht⟩ := mob_iter_tendsto A hc hn0 hρx
    obtain ⟨k, hk1, hk2⟩ := (hd.and (ht.eventually (isOpen_Ioo.mem_nhds hρab))).exists
    exact ⟨_, Or.inl (Γ.zpow_mem hmem k), hk1, hk2⟩
  · obtain ⟨ρ, hρa, hρb⟩ := exists_rat_btwn hab
    obtain ⟨A, hc, hρ⟩ := hA ρ
    obtain ⟨n, hn, hmem⟩ := exists_conjT_mem hΓ A
    have hn0 : (n : ℤ) ≠ 0 := by omega
    have hρab : (A 0 0 : ℝ) / (A 1 0 : ℝ) ∈ Ioo a b := by rw [hρ]; exact ⟨hρa, hρb⟩
    obtain ⟨hd, ht⟩ := ratio_iter_tendsto A hc hn0
    obtain ⟨k, hk1, hk2⟩ := (hd.and (ht.eventually (isOpen_Ioo.mem_nhds hρab))).exists
    exact ⟨_, Or.inl (Γ.zpow_mem hmem k), hk1, hk2⟩

/-! ### Helpers for row 9.5.5 -/

/-- Part (1) of row 9.5.5: on the line `w = -d/c + iy`, `σw = a/c + i/(c²y)` and `cw + d = icy`. -/
private lemma cc_line (σ : SL(2, ℤ)) (hc : σ 1 0 ≠ 0) (y : ℝ) :
    jAut σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) = I * ((σ 1 0 : ℝ) * y) ∧
    (0 < y → mob σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) =
      (((σ 0 0 : ℝ) / (σ 1 0 : ℝ) : ℝ) : ℂ) + ((1 / ((σ 1 0 : ℝ) ^ 2 * y) : ℝ) : ℂ) * I) := by
  have hc' : (σ 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hdet : (σ 0 0 : ℂ) * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have := σ.2; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  have hj : jAut σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) = I * ((σ 1 0 : ℝ) * y) := by
    unfold jAut; push_cast; field_simp; ring
  refine ⟨hj, fun hy => ?_⟩
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold mob; rw [hj]
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * hdet - I_sq

/-- `y^s e^{-by} → 0`, in the form used below. -/
private lemma cc_small (s b : ℝ) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, y ^ s * Real.exp (-b * y) ≤ ε :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).eventually (ge_mem_nhds hε)

/-- **Core asymptotic estimate** for row 9.5.5: a finite exponential sum
`D = ∑_{ν ∈ S} e_ν B_ν + R` with `|e_ν(y)| = e^{-2πνy}` (all `ν < 0`), whose most negative
surviving exponent `μ` has coefficient `|B_μ| ≥ c₁ y^{-m}`, while all `B_ν`, `R` are `O(y^k)`,
satisfies `|D(y)| ≥ e^{-πμy}` for all large `y`. -/
private lemma cc_asymp (S : Finset ℝ) {μ : ℝ} (hμS : μ ∈ S) (hμ : μ < 0)
    (e B : ℝ → ℝ → ℂ) (R D : ℝ → ℂ)
    (he : ∀ ν y, ‖e ν y‖ = Real.exp (-2 * π * ν * y))
    (hD : ∀ᶠ y : ℝ in atTop, D y = ∑ ν ∈ S, e ν y * B ν y + R y)
    (ha : ∀ᶠ y : ℝ in atTop, ∀ ν ∈ S, ν < μ → B ν y = 0)
    {c₁ m : ℝ} (hc₁ : 0 < c₁) (hb : ∀ᶠ y : ℝ in atTop, c₁ * y ^ (-m) ≤ ‖B μ y‖)
    {C k : ℝ} (hC : ∀ᶠ y : ℝ in atTop, (∀ ν ∈ S, ‖B ν y‖ ≤ C * y ^ k) ∧ ‖R y‖ ≤ C * y ^ k) :
    ∀ᶠ y : ℝ in atTop, Real.exp (-π * μ * y) ≤ ‖D y‖ := by
  classical
  -- the gap `δ` above `μ`
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ S, μ < ν → μ + δ ≤ ν := by
    by_cases hne : (S.filter (fun ν ↦ μ < ν)).Nonempty
    · refine ⟨(S.filter (fun ν ↦ μ < ν)).min' hne - μ, ?_, fun ν hν hlt => ?_⟩
      · have := (Finset.mem_filter.1 ((S.filter (fun ν ↦ μ < ν)).min'_mem hne)).2; linarith
      · have := Finset.min'_le _ ν (Finset.mem_filter.2 ⟨hν, hlt⟩); linarith
    · refine ⟨1, one_pos, fun ν hν hlt => absurd ⟨ν, Finset.mem_filter.2 ⟨hν, hlt⟩⟩ hne⟩
  set C' := max C 0
  set N : ℝ := (S.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  -- three small terms
  have h1 := cc_small (k + m) (2 * π * δ) (by positivity) (ε := c₁ / (4 * (N * C' + 1))) (by positivity)
  have h2 := cc_small (k + m) (-(2 * π * μ)) (by nlinarith [Real.pi_pos]) (ε := c₁ / (4 * (C' + 1)))
    (by positivity)
  have h3 := cc_small m (-(π * μ)) (by nlinarith [Real.pi_pos]) (ε := c₁ / 4) (by positivity)
  filter_upwards [hD, ha, hb, hC, h1, h2, h3, eventually_gt_atTop (0 : ℝ)] with y hDy hay hby hCy
    h1y h2y h3y hy
  obtain ⟨hBy, hRy⟩ := hCy
  have hBy' : ∀ ν ∈ S, ‖B ν y‖ ≤ C' * y ^ k := fun ν hν =>
    (hBy ν hν).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hRy' : ‖R y‖ ≤ C' * y ^ k := hRy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hC'0 : 0 ≤ C' := le_max_right _ _
  -- the other terms
  have hrest : ‖∑ ν ∈ S.erase μ, e ν y * B ν y‖ ≤
      N * (C' * y ^ k * Real.exp (-2 * π * (μ + δ) * y)) := by
    calc ‖∑ ν ∈ S.erase μ, e ν y * B ν y‖ ≤ ∑ ν ∈ S.erase μ, ‖e ν y * B ν y‖ := norm_sum_le _ _
      _ ≤ ∑ ν ∈ S.erase μ, C' * y ^ k * Real.exp (-2 * π * (μ + δ) * y) := by
          refine Finset.sum_le_sum (fun ν hν => ?_)
          have hνS := Finset.mem_of_mem_erase hν
          have hνμ := Finset.ne_of_mem_erase hν
          rcases lt_or_gt_of_ne hνμ with hlt | hgt
          · rw [hay ν hνS hlt, mul_zero, norm_zero]; positivity
          · rw [norm_mul, he, mul_comm]
            have hg := hgap ν hνS hgt
            have hg2 := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * π * y)
            exact mul_le_mul (hBy' ν hνS) (Real.exp_le_exp.2 (by linarith))
              (by positivity) (by positivity)
      _ = ((S.erase μ).card : ℝ) * (C' * y ^ k * Real.exp (-2 * π * (μ + δ) * y)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (C' * y ^ k * Real.exp (-2 * π * (μ + δ) * y)) := by
          have := Finset.card_erase_le (s := S) (a := μ)
          gcongr
          show ((S.erase μ).card : ℝ) ≤ (S.card : ℝ)
          exact_mod_cast this
  have hmain : Real.exp (-2 * π * μ * y) * (c₁ * y ^ (-m)) ≤ ‖e μ y * B μ y‖ := by
    rw [norm_mul, he]; gcongr
  rw [hDy, ← Finset.add_sum_erase S _ hμS]
  have htri : ‖e μ y * B μ y‖ - ‖∑ ν ∈ S.erase μ, e ν y * B ν y‖ - ‖R y‖ ≤
      ‖e μ y * B μ y + ∑ ν ∈ S.erase μ, e ν y * B ν y + R y‖ := by
    have a1 := norm_add_le (e μ y * B μ y + ∑ ν ∈ S.erase μ, e ν y * B ν y + R y)
      (-(∑ ν ∈ S.erase μ, e ν y * B ν y) - R y)
    have a2 := norm_sub_le (-(∑ ν ∈ S.erase μ, e ν y * B ν y)) (R y)
    rw [norm_neg] at a2
    have : e μ y * B μ y + ∑ ν ∈ S.erase μ, e ν y * B ν y + R y +
        (-(∑ ν ∈ S.erase μ, e ν y * B ν y) - R y) = e μ y * B μ y := by ring
    rw [this] at a1
    linarith
  refine le_trans ?_ htri
  -- now pure real analysis
  have hym : 0 < y ^ m := Real.rpow_pos_of_pos hy m
  have hyk : y ^ (k + m) = y ^ k * y ^ m := Real.rpow_add hy k m
  have hyneg : y ^ (-m) * y ^ m = 1 := by rw [← Real.rpow_add hy]; simp
  have e1 : Real.exp (-2 * π * (μ + δ) * y) = Real.exp (-2 * π * μ * y) * Real.exp (-(2 * π * δ) * y) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : (1 : ℝ) = Real.exp (-2 * π * μ * y) * Real.exp (-(-(2 * π * μ)) * y) := by
    rw [← Real.exp_add]; ring_nf; simp
  have e3 : Real.exp (-π * μ * y) = Real.exp (-2 * π * μ * y) * Real.exp (-(-(π * μ)) * y) := by
    rw [← Real.exp_add]; ring_nf
  set E := Real.exp (-2 * π * μ * y) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- multiply the target by `y^m / E`
  have key : Real.exp (-π * μ * y) + N * (C' * y ^ k * Real.exp (-2 * π * (μ + δ) * y)) +
      C' * y ^ k ≤ E * (c₁ * y ^ (-m)) := by
    rw [e3, e1]
    have hk1 : y ^ k * Real.exp (-(2 * π * δ) * y) * y ^ m ≤ c₁ / (4 * (N * C' + 1)) := by
      rw [mul_right_comm, ← hyk]; exact h1y
    have hk2 : y ^ k * y ^ m ≤ E * (c₁ / (4 * (C' + 1))) := by
      rw [← hyk]
      have := mul_le_mul_of_nonneg_left h2y hE0.le
      have h1' : E * Real.exp (-(-(2 * π * μ)) * y) = 1 := e2.symm
      calc y ^ (k + m) = y ^ (k + m) * (E * Real.exp (-(-(2 * π * μ)) * y)) := by rw [h1', mul_one]
        _ = E * (y ^ (k + m) * Real.exp (-(-(2 * π * μ)) * y)) := by ring
        _ ≤ _ := this
    have hk3 : Real.exp (-(-(π * μ)) * y) * y ^ m ≤ c₁ / 4 := by rw [mul_comm]; exact h3y
    -- multiply everything by `y^m`
    have hmul : (E * Real.exp (-(-(π * μ)) * y) + N * (C' * y ^ k * (E * Real.exp (-(2 * π * δ) * y))) +
        C' * y ^ k) * y ^ m ≤ (E * (c₁ * y ^ (-m))) * y ^ m := by
      have r1 : (E * (c₁ * y ^ (-m))) * y ^ m = E * c₁ := by
        rw [mul_assoc, mul_assoc, hyneg, mul_one]
      rw [r1]
      have t1 : E * Real.exp (-(-(π * μ)) * y) * y ^ m ≤ E * (c₁ / 4) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk3 hE0.le
      have t2 : N * (C' * y ^ k * (E * Real.exp (-(2 * π * δ) * y))) * y ^ m ≤ E * (c₁ / 4) := by
        have : N * (C' * y ^ k * (E * Real.exp (-(2 * π * δ) * y))) * y ^ m =
            E * ((N * C') * (y ^ k * Real.exp (-(2 * π * δ) * y) * y ^ m)) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_left _ hE0.le
        calc (N * C') * (y ^ k * Real.exp (-(2 * π * δ) * y) * y ^ m)
            ≤ (N * C') * (c₁ / (4 * (N * C' + 1))) := by gcongr
          _ ≤ c₁ / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_nonneg hN hC'0]
      have t3 : C' * y ^ k * y ^ m ≤ E * (c₁ / 4) := by
        rw [mul_assoc]
        calc C' * (y ^ k * y ^ m) ≤ C' * (E * (c₁ / (4 * (C' + 1)))) := by gcongr
          _ ≤ E * (c₁ / 4) := by
              rw [mul_left_comm]
              apply mul_le_mul_of_nonneg_left _ hE0.le
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      nlinarith
    exact le_of_mul_le_mul_right hmul hym
  linarith [hmain, hrest, hRy']

private lemma cc_one_sub_exp {x : ℝ} (hx : |x| ≤ 1) : |x| / 2 ≤ |1 - Real.exp (-x)| := by
  rcases le_or_gt 0 x with h | h
  · have h1 : Real.exp (-x) * (1 + x) ≤ 1 := by
      have := Real.add_one_le_exp x
      calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    have hx1 : x ≤ 1 := by rw [abs_of_nonneg h] at hx; exact hx
    rw [abs_of_nonneg h, abs_of_nonneg (by nlinarith [Real.exp_pos (-x)])]
    nlinarith [Real.exp_pos (-x)]
  · have := Real.add_one_le_exp (-x)
    rw [abs_of_neg h, abs_of_nonpos (by linarith)]
    linarith

/-- Lower bound for the leading coefficient `B(y) = J_κ p - u e^{-2πc'/(c²y)} J_λ q` (Case II). -/
private lemma cc_lower {κ lam c' A cc : ℝ} (hA : 0 < A) (hcc : 0 < cc) {u p q : ℂ} (hu : ‖u‖ = 1)
    (hpq : p ≠ 0 ∨ q ≠ 0) (hcase : ¬(c' = 0 ∧ lam = κ)) (Jk Jl : ℝ → ℂ)
    (hJk : ∀ y, 0 < y → ‖Jk y‖ = A ^ κ * y ^ κ) (hJl : ∀ y, 0 < y → ‖Jl y‖ = A ^ lam * y ^ lam)
    (hJeq : lam = κ → ∀ y, Jl y = Jk y) :
    ∃ c₁ m : ℝ, 0 < c₁ ∧ ∀ᶠ y : ℝ in atTop,
      c₁ * y ^ (-m) ≤ ‖Jk y * p - u * (Real.exp (-2 * π * c' / (cc * y)) : ℂ) * Jl y * q‖ := by
  set E : ℝ → ℝ := fun y ↦ Real.exp (-2 * π * c' / (cc * y)) with hE
  have hEpos : ∀ y, 0 < E y := fun y => Real.exp_pos _
  -- `E → 1`
  have hEt : Tendsto E atTop (𝓝 1) := by
    have : Tendsto (fun y : ℝ ↦ -2 * π * c' / (cc * y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ cc * y) atTop atTop := tendsto_id.const_mul_atTop hcc
      simpa using (tendsto_const_nhds (x := -2 * π * c')).div_atTop h1
    have h2 := (Real.continuous_exp.tendsto 0).comp this
    rw [Real.exp_zero] at h2
    exact h2
  have hEge : ∀ᶠ y : ℝ in atTop, 1 / 2 ≤ E y := hEt.eventually (le_mem_nhds (by norm_num))
  have hEle : ∀ᶠ y : ℝ in atTop, E y ≤ 2 := hEt.eventually (ge_mem_nhds (by norm_num))
  have hnE : ∀ y, ‖u * (E y : ℂ)‖ = E y := fun y => by
    rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hEpos y)]
  rcases eq_or_ne q 0 with hq | hq
  · -- `q = 0`
    have hp : p ≠ 0 := hpq.resolve_right (not_not.2 hq)
    refine ⟨A ^ κ * ‖p‖, -κ, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hq, mul_zero, sub_zero, norm_mul, hJk y hy, neg_neg]; ring_nf; rfl
  rcases eq_or_ne p 0 with hp | hp
  · -- `p = 0`
    refine ⟨A ^ lam * ‖q‖ / 2, -lam, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hEge] with y hy hE1
    rw [hp, mul_zero, zero_sub, norm_neg, norm_mul, norm_mul, hnE, hJl y hy, neg_neg]
    have : 0 ≤ A ^ lam * y ^ lam * ‖q‖ := by positivity
    nlinarith
  -- `p, q ≠ 0`
  rcases lt_trichotomy lam κ with hlk | hlk | hlk
  · -- `κ > λ`
    refine ⟨A ^ κ * ‖p‖ / 2, -κ, by positivity, ?_⟩
    have hgrow : Tendsto (fun y : ℝ ↦ y ^ (κ - lam)) atTop atTop := tendsto_rpow_atTop (by linarith)
    have hbig := hgrow.eventually_ge_atTop (4 * A ^ lam * ‖q‖ / (A ^ κ * ‖p‖))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hEle, hbig] with y hy hE2 hyb
    have h1 := norm_sub_norm_le (Jk y * p) (u * (E y : ℂ) * Jl y * q)
    rw [norm_mul, hJk y hy, norm_mul, norm_mul, hnE, hJl y hy] at h1
    rw [neg_neg]
    have hsplit : y ^ κ = y ^ (κ - lam) * y ^ lam := by rw [← Real.rpow_add hy]; ring_nf
    have hAp : 0 < A ^ κ * ‖p‖ := by positivity
    have hyl : 0 < y ^ lam := Real.rpow_pos_of_pos hy _
    have hX : 4 * A ^ lam * ‖q‖ * y ^ lam ≤ A ^ κ * y ^ κ * ‖p‖ := by
      rw [hsplit]
      calc 4 * A ^ lam * ‖q‖ * y ^ lam
          = (A ^ κ * ‖p‖) * (4 * A ^ lam * ‖q‖ / (A ^ κ * ‖p‖)) * y ^ lam := by field_simp
        _ ≤ (A ^ κ * ‖p‖) * y ^ (κ - lam) * y ^ lam := by gcongr
        _ = _ := by ring
    have hY : E y * (A ^ lam * y ^ lam) * ‖q‖ ≤ 2 * A ^ lam * ‖q‖ * y ^ lam := by
      have : 0 ≤ A ^ lam * y ^ lam * ‖q‖ := by positivity
      nlinarith
    nlinarith
  · -- `κ = λ`, hence `c' ≠ 0`
    have hc' : c' ≠ 0 := fun h => hcase ⟨h, hlk⟩
    have hJ := hJeq hlk
    by_cases hpu : p = u * q
    · -- `p = u q`: `|1 - E| ≥ π |c'| / (cc y)`
      refine ⟨A ^ κ * ‖q‖ * (π * |c'| / cc), 1 - κ, by positivity, ?_⟩
      have hsm : ∀ᶠ y : ℝ in atTop, |2 * π * c' / (cc * y)| ≤ 1 := by
        have : Tendsto (fun y : ℝ ↦ 2 * π * c' / (cc * y)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun y : ℝ ↦ cc * y) atTop atTop := tendsto_id.const_mul_atTop hcc
          simpa using (tendsto_const_nhds (x := 2 * π * c')).div_atTop h1
        filter_upwards [this.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with y hy
        rw [Real.dist_eq, sub_zero] at hy; exact hy
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with y hy hsy
      rw [hJ, hpu]
      have : Jk y * (u * q) - u * (E y : ℂ) * Jk y * q = Jk y * u * q * (1 - (E y : ℂ)) := by ring
      rw [this, norm_mul, norm_mul, norm_mul, hu, hJk y hy, mul_one]
      have h1E : ‖(1 : ℂ) - (E y : ℂ)‖ = |1 - Real.exp (-(2 * π * c' / (cc * y)))| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simp only [hE]; ring_nf
      rw [h1E]
      have hb := cc_one_sub_exp hsy
      have hval : |2 * π * c' / (cc * y)| / 2 = π * |c'| / cc * y ^ (-1 : ℝ) := by
        rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
          abs_of_pos (by positivity : 0 < cc * y), Real.rpow_neg_one]
        field_simp
      rw [hval] at hb
      have hyk : y ^ (-(1 - κ)) = y ^ κ * y ^ (-1 : ℝ) := by rw [← Real.rpow_add hy]; ring_nf
      rw [hyk]
      have : 0 ≤ A ^ κ * y ^ κ * ‖q‖ := by positivity
      calc A ^ κ * ‖q‖ * (π * |c'| / cc) * (y ^ κ * y ^ (-1 : ℝ))
          = (A ^ κ * y ^ κ * ‖q‖) * (π * |c'| / cc * y ^ (-1 : ℝ)) := by ring
        _ ≤ (A ^ κ * y ^ κ * ‖q‖) * |1 - Real.exp (-(2 * π * c' / (cc * y)))| := by gcongr
        _ = _ := by ring
    · -- `p ≠ u q`
      have hd : 0 < ‖p - u * q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpu)
      refine ⟨A ^ κ * ‖p - u * q‖ / 2, -κ, by positivity, ?_⟩
      have hcont : Tendsto (fun y ↦ ‖p - u * (E y : ℂ) * q‖) atTop (𝓝 ‖p - u * q‖) := by
        have : Tendsto (fun y ↦ (E y : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto _).comp hEt
        have := ((tendsto_const_nhds (x := p)).sub ((tendsto_const_nhds (x := u)).mul this |>.mul
          (tendsto_const_nhds (x := q)))).norm
        simpa using this
      filter_upwards [eventually_gt_atTop (0 : ℝ), hcont.eventually (le_mem_nhds (by linarith :
          ‖p - u * q‖ / 2 < ‖p - u * q‖))] with y hy hyc
      rw [hJ, neg_neg]
      have : Jk y * p - u * (E y : ℂ) * Jk y * q = Jk y * (p - u * (E y : ℂ) * q) := by ring
      rw [this, norm_mul, hJk y hy]
      have : 0 ≤ A ^ κ * y ^ κ := by positivity
      calc A ^ κ * ‖p - u * q‖ / 2 * y ^ κ = (A ^ κ * y ^ κ) * (‖p - u * q‖ / 2) := by ring
        _ ≤ _ := by gcongr
  · -- `λ > κ`
    refine ⟨A ^ lam * ‖q‖ / 4, -lam, by positivity, ?_⟩
    have hgrow : Tendsto (fun y : ℝ ↦ y ^ (lam - κ)) atTop atTop := tendsto_rpow_atTop (by linarith)
    have hbig := hgrow.eventually_ge_atTop (4 * A ^ κ * ‖p‖ / (A ^ lam * ‖q‖))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hEge, hbig] with y hy hE1 hyb
    have h1 := norm_sub_norm_le (u * (E y : ℂ) * Jl y * q) (Jk y * p)
    rw [norm_sub_rev, norm_mul, norm_mul, hnE, hJl y hy, norm_mul, hJk y hy] at h1
    rw [neg_neg]
    have hsplit : y ^ lam = y ^ (lam - κ) * y ^ κ := by rw [← Real.rpow_add hy]; ring_nf
    have hAq : 0 < A ^ lam * ‖q‖ := by positivity
    have : A ^ κ * y ^ κ * ‖p‖ ≤ A ^ lam * y ^ lam * ‖q‖ / 4 := by
      rw [hsplit]
      calc A ^ κ * y ^ κ * ‖p‖
          = (A ^ lam * ‖q‖) * (4 * A ^ κ * ‖p‖ / (A ^ lam * ‖q‖)) * y ^ κ / 4 := by field_simp
        _ ≤ (A ^ lam * ‖q‖) * y ^ (lam - κ) * y ^ κ / 4 := by gcongr
        _ = _ := by ring
    have hE' : A ^ lam * y ^ lam * ‖q‖ / 2 ≤ E y * (A ^ lam * y ^ lam) * ‖q‖ := by
      have : 0 ≤ A ^ lam * y ^ lam * ‖q‖ := by positivity
      nlinarith
    linarith

private lemma cc_norm_ee (x : ℝ) (τ : ℂ) : ‖ee ((x : ℂ) * τ)‖ = Real.exp (-2 * π * x * τ.im) := by
  unfold ee; rw [Complex.norm_exp]; congr 1; simp [mul_re]; ring

private lemma cc_norm_J {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (κ : ℝ) :
    ‖(I * (c * y : ℂ)) ^ (κ : ℂ)‖ = |c| ^ κ * y ^ κ := by
  have hne : I * (c * y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast mul_ne_zero hc hy.ne')
  rw [Complex.norm_cpow_of_ne_zero hne, ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
  rw [norm_mul, Complex.norm_I, one_mul, show ((c : ℂ) * (y : ℂ)) = ((c * y : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hy, Real.mul_rpow (abs_nonneg _) hy.le]

/-- `e(c'(r + it)) = e(c'r) e^{-2πc't}`. -/
private lemma cc_ee_split (c' r t : ℝ) :
    ee ((c' : ℂ) * ((r : ℂ) + (t : ℂ) * I)) = ee ((c' : ℂ) * (r : ℂ)) * (Real.exp (-2 * π * c' * t) : ℂ) := by
  unfold ee; rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring_nf; rw [I_sq]; ring

private lemma cc_eval (P : FinExpSum) {S : Finset ℝ} (hS : P.exps ⊆ S) (τ : ℂ) :
    P.eval τ = ∑ ν ∈ S, P.c ν * ee ((ν : ℂ) * τ) := by
  unfold FinExpSum.eval FinExpSum.c
  rw [← Finset.sum_subset hS (fun ν _ hν => by rw [if_neg hν, zero_mul])]
  exact Finset.sum_congr rfl (fun ν hν => by rw [if_pos hν])

private lemma cc_c_eq_zero (P : FinExpSum) {ν : ℝ} (h : ν ∉ P.exps) : P.c ν = 0 := by
  unfold FinExpSum.c; rw [if_neg h]

private lemma cc_to_sing {μ c2 : ℝ} (hμ : μ < 0) (hc2 : 0 < c2) {f : ℝ → ℂ}
    (h : ∀ᶠ y : ℝ in atTop, Real.exp (-π * μ * y) ≤ ‖f (1 / (c2 * y))‖) :
    ∃ η t₀ : ℝ, 0 < η ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → Real.exp (η / t) ≤ ‖f t‖ := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 h
  have hM : 0 < max Y 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hη : 0 < -π * μ / c2 := div_pos (by nlinarith [Real.pi_pos]) hc2
  refine ⟨-π * μ / c2, 1 / (c2 * max Y 1), hη, by positivity, fun t ht0 htt0 => ?_⟩
  have hyY : Y ≤ 1 / (c2 * t) := by
    rw [lt_div_iff₀ (by positivity)] at htt0
    rw [le_div_iff₀ (by positivity)]
    have := le_max_left Y 1
    have h1 : Y * (c2 * t) ≤ max Y 1 * (c2 * t) := mul_le_mul_of_nonneg_right this (by positivity)
    calc Y * (c2 * t) ≤ max Y 1 * (c2 * t) := h1
      _ = t * (c2 * max Y 1) := by ring
      _ ≤ 1 := htt0.le
  have h1 := hY (1 / (c2 * t)) hyY
  have h2 : 1 / (c2 * (1 / (c2 * t))) = t := by field_simp
  rw [h2] at h1
  have h3 : -π * μ / c2 / t = -π * μ * (1 / (c2 * t)) := by field_simp
  rw [h3]; exact h1

/-! ### Row 9.5.5: comparison at one cusp (`p8:lem:cuspcompare`) -/

/-- **Lemma 9.5.5** (`p8:lem:cuspcompare`). Let `σ = (a b; c d) ∈ SL₂(ℤ)`, `c ≠ 0`, `r = a/c`,
`κ, λ, c' ∈ ℝ`, and let `Φ₁, Φ₂` satisfy, on the vertical line `w = -d/c + iy`, `y ≥ y₀`,
`Φ₁(σw) = (cw + d)^κ [P(w) + p₀ + ρ₁(y)]`, `Φ₂(σw) = (cw + d)^λ [Q(w) + q₀ + ρ₂(y)]`, with finite
sums `P, Q` over exponents `< 0`, `|ρᵢ(y)| ≤ C e^{-εy}` (principal branches). Let `β` be radially
bounded at `r` and `D = Φ₁ - e(c'τ) Φ₂ + β`.
(1) `σ(-d/c + iy) = r + it` with `t = 1/(c² y)`;
(2) if `P, Q` are not both zero, then either `D` has an exponential singularity at `r`, or
`c' = 0`, `λ = κ` and `Q = P`. -/
theorem cusp_comparison (σ : SL(2, ℤ)) (hc : σ 1 0 ≠ 0) (κ lam c' : ℝ) :
    let r : ℝ := (σ 0 0 : ℝ) / (σ 1 0 : ℝ)
    (∀ y : ℝ, 0 < y →
      mob σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) =
        (r : ℂ) + ((1 / ((σ 1 0 : ℝ) ^ 2 * y) : ℝ) : ℂ) * I) ∧
    (∀ (Φ₁ Φ₂ β : ℂ → ℂ) (P Q : FinExpSum) (p₀ q₀ : ℂ) (ρ₁ ρ₂ : ℝ → ℂ) (C ε y₀ : ℝ),
      (∀ ν ∈ P.exps, ν < 0) → (∀ ν ∈ Q.exps, ν < 0) → 0 < ε → 0 < y₀ →
      (∀ y : ℝ, y₀ ≤ y → ‖ρ₁ y‖ ≤ C * Real.exp (-ε * y) ∧ ‖ρ₂ y‖ ≤ C * Real.exp (-ε * y)) →
      (∀ y : ℝ, y₀ ≤ y →
        let w : ℂ := -((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I
        Φ₁ (mob σ w) = jAut σ w ^ (κ : ℂ) * (P.eval w + p₀ + ρ₁ y) ∧
        Φ₂ (mob σ w) = jAut σ w ^ (lam : ℂ) * (Q.eval w + q₀ + ρ₂ y)) →
      RadiallyBoundedAt β r →
      (P.c ≠ 0 ∨ Q.c ≠ 0) →
      HasExpSingAt (fun τ ↦ Φ₁ τ - ee ((c' : ℂ) * τ) * Φ₂ τ + β τ) r ∨
        (c' = 0 ∧ lam = κ ∧ Q.c = P.c)) := by
  intro r
  have hcR : ((σ 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  refine ⟨fun y hy => (cc_line σ hc y).2 hy, ?_⟩
  intro Φ₁ Φ₂ β P Q p₀ q₀ ρ₁ ρ₂ C ε y₀ hPneg hQneg hε hy₀ hρ hΦ hβ hPQ
  by_cases hcase : c' = 0 ∧ lam = κ ∧ Q.c = P.c
  · exact Or.inr hcase
  left
  classical
  set c : ℝ := ((σ 1 0 : ℤ) : ℝ) with hcdef
  have hc2 : 0 < c ^ 2 := by positivity
  have hc1 : 1 ≤ c ^ 2 := by
    have : (1 : ℤ) ≤ (σ 1 0) ^ 2 := by
      have := sq_nonneg (σ 1 0); rcases (σ 1 0).lt_or_gt_of_ne hc with h | h <;> nlinarith
    rw [hcdef]; exact_mod_cast this
  set w : ℝ → ℂ := fun y ↦ -((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I with hw
  set tt : ℝ → ℝ := fun y ↦ 1 / (c ^ 2 * y) with htt
  set u : ℂ := ee ((c' : ℂ) * (r : ℂ)) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, show (c' : ℂ) * (r : ℂ) = ((c' * r : ℝ) : ℂ) by push_cast; ring]
    unfold ee; rw [Complex.norm_exp]; simp
  set Ef : ℝ → ℂ := fun y ↦ u * (Real.exp (-2 * π * c' / (c ^ 2 * y)) : ℂ) with hEf
  set J : ℝ → ℂ := fun y ↦ I * (c * y : ℂ) with hJ
  have hJline : ∀ y, jAut σ (w y) = J y := fun y => (cc_line σ hc y).1
  set Jk : ℝ → ℂ := fun y ↦ J y ^ (κ : ℂ)
  set Jl : ℝ → ℂ := fun y ↦ J y ^ (lam : ℂ)
  have hJk : ∀ y, 0 < y → ‖Jk y‖ = |c| ^ κ * y ^ κ := fun y hy => cc_norm_J hcR hy κ
  have hJl : ∀ y, 0 < y → ‖Jl y‖ = |c| ^ lam * y ^ lam := fun y hy => cc_norm_J hcR hy lam
  set Sx : Finset ℝ := P.exps ∪ Q.exps with hSx
  set e : ℝ → ℝ → ℂ := fun ν y ↦ ee ((ν : ℂ) * w y) with he
  have hen : ∀ ν y, ‖e ν y‖ = Real.exp (-2 * π * ν * y) := fun ν y => by
    simp only [he]; rw [cc_norm_ee]; congr 2; simp [hw]
  set B : ℝ → ℝ → ℂ := fun ν y ↦ Jk y * P.c ν - Ef y * Jl y * Q.c ν with hB
  set R : ℝ → ℂ := fun y ↦ Jk y * (p₀ + ρ₁ y) - Ef y * Jl y * (q₀ + ρ₂ y) +
    β ((r : ℂ) + (tt y : ℂ) * I) with hR
  set D : ℂ → ℂ := fun τ ↦ Φ₁ τ - ee ((c' : ℂ) * τ) * Φ₂ τ + β τ with hDdef
  -- the decomposition
  have hD : ∀ᶠ y : ℝ in atTop, D ((r : ℂ) + (tt y : ℂ) * I) = ∑ ν ∈ Sx, e ν y * B ν y + R y := by
    filter_upwards [eventually_ge_atTop y₀] with y hy
    have hy0 : 0 < y := lt_of_lt_of_le hy₀ hy
    have hmob : mob σ (w y) = (r : ℂ) + (tt y : ℂ) * I := (cc_line σ hc y).2 hy0
    obtain ⟨h1, h2⟩ := hΦ y hy
    rw [hmob, hJline] at h1 h2
    have hPe : P.eval (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) = ∑ ν ∈ Sx, P.c ν * e ν y :=
      cc_eval P (S := Sx) Finset.subset_union_left _
    have hQe : Q.eval (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) = ∑ ν ∈ Sx, Q.c ν * e ν y :=
      cc_eval Q (S := Sx) Finset.subset_union_right _
    rw [hPe] at h1; rw [hQe] at h2
    simp only [hDdef]
    rw [h1, h2, cc_ee_split]
    have hE : ee ((c' : ℂ) * (r : ℂ)) * (Real.exp (-2 * π * c' * tt y) : ℂ) = Ef y := by
      simp only [hEf, htt, hu]; congr 2; field_simp
    rw [hE]
    have hsum : ∑ ν ∈ Sx, e ν y * B ν y =
        Jk y * ∑ ν ∈ Sx, P.c ν * e ν y - Ef y * Jl y * ∑ ν ∈ Sx, Q.c ν * e ν y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun ν _ => by simp only [hB]; ring)
    rw [hsum]
    simp only [hR, Jk, Jl]
    ring
  -- uniform bounds
  obtain ⟨Cβ, tβ, htβ, hβb⟩ := hβ
  set k : ℝ := max (max κ lam) 0 with hk
  set MP : ℝ := ∑ ν ∈ Sx, ‖P.c ν‖
  set MQ : ℝ := ∑ ν ∈ Sx, ‖Q.c ν‖
  set eC : ℝ := Real.exp (2 * π * |c'|)
  set K : ℝ := |c| ^ κ * (MP + ‖p₀‖ + |C|) + eC * |c| ^ lam * (MQ + ‖q₀‖ + |C|) + |Cβ|
  have hEfb : ∀ y, 1 ≤ y → ‖Ef y‖ ≤ eC := fun y hy => by
    simp only [hEf]
    rw [norm_mul, hun, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have h1 : 1 ≤ c ^ 2 * y := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    have : -2 * π * c' ≤ 2 * π * |c'| := by nlinarith [neg_abs_le c', Real.pi_pos]
    have h2 : 2 * π * |c'| ≤ 2 * π * |c'| * (c ^ 2 * y) :=
      le_mul_of_one_le_right (by positivity) h1
    linarith
  have hC : ∀ᶠ y : ℝ in atTop, (∀ ν ∈ Sx, ‖B ν y‖ ≤ K * y ^ k) ∧ ‖R y‖ ≤ K * y ^ k := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop y₀,
      eventually_gt_atTop (1 / (c ^ 2 * tβ))] with y hy1 hyy₀ hyβ
    have hy0 : 0 < y := by linarith
    have hyk : ∀ x : ℝ, x ≤ k → y ^ x ≤ y ^ k := fun x hx => Real.rpow_le_rpow_of_exponent_le hy1 hx
    have hk1 : 1 ≤ y ^ k := Real.one_le_rpow hy1 (le_max_right _ _)
    have hκk : y ^ κ ≤ y ^ k := hyk κ (le_trans (le_max_left _ _) (le_max_left _ _))
    have hlk : y ^ lam ≤ y ^ k := hyk lam (le_trans (le_max_right _ _) (le_max_left _ _))
    have hJkb : ‖Jk y‖ ≤ |c| ^ κ * y ^ k := by rw [hJk y hy0]; gcongr
    have hJlb : ‖Jl y‖ ≤ |c| ^ lam * y ^ k := by rw [hJl y hy0]; gcongr
    have hE := hEfb y hy1
    have hyk0 : 0 ≤ y ^ k := by positivity
    have hρ' := hρ y hyy₀
    have hρ1 : ‖ρ₁ y‖ ≤ |C| := hρ'.1.trans (by
      have : Real.exp (-ε * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc C * Real.exp (-ε * y) ≤ |C| * Real.exp (-ε * y) := by gcongr; exact le_abs_self C
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _)
    have hρ2 : ‖ρ₂ y‖ ≤ |C| := hρ'.2.trans (by
      have : Real.exp (-ε * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc C * Real.exp (-ε * y) ≤ |C| * Real.exp (-ε * y) := by gcongr; exact le_abs_self C
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _)
    have htβ' : tt y < tβ := by
      simp only [htt]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hyβ
      nlinarith
    have hβy : ‖β ((r : ℂ) + (tt y : ℂ) * I)‖ ≤ |Cβ| :=
      (hβb (tt y) (by simp only [htt]; positivity) htβ').trans (le_abs_self _)
    have hMP : ∀ ν ∈ Sx, ‖P.c ν‖ ≤ MP := fun ν hν =>
      Finset.single_le_sum (f := fun ν ↦ ‖P.c ν‖) (fun _ _ => norm_nonneg _) hν
    have hMQ : ∀ ν ∈ Sx, ‖Q.c ν‖ ≤ MQ := fun ν hν =>
      Finset.single_le_sum (f := fun ν ↦ ‖Q.c ν‖) (fun _ _ => norm_nonneg _) hν
    have hMP0 : 0 ≤ MP := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hMQ0 : 0 ≤ MQ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have heC : 0 ≤ eC := (Real.exp_pos _).le
    refine ⟨fun ν hν => ?_, ?_⟩
    · simp only [hB]
      calc ‖Jk y * P.c ν - Ef y * Jl y * Q.c ν‖
          ≤ ‖Jk y‖ * ‖P.c ν‖ + ‖Ef y‖ * ‖Jl y‖ * ‖Q.c ν‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul]
        _ ≤ (|c| ^ κ * y ^ k) * MP + eC * (|c| ^ lam * y ^ k) * MQ := by
            gcongr
            · exact hMP ν hν
            · exact hMQ ν hν
        _ ≤ K * y ^ k := by
            have : 0 ≤ |c| ^ κ * (‖p₀‖ + |C|) * y ^ k + eC * |c| ^ lam * (‖q₀‖ + |C|) * y ^ k +
                |Cβ| * y ^ k := by positivity
            simp only [K]; nlinarith
    · simp only [hR]
      calc ‖Jk y * (p₀ + ρ₁ y) - Ef y * Jl y * (q₀ + ρ₂ y) + β ((r : ℂ) + (tt y : ℂ) * I)‖
          ≤ ‖Jk y‖ * (‖p₀‖ + ‖ρ₁ y‖) + ‖Ef y‖ * ‖Jl y‖ * (‖q₀‖ + ‖ρ₂ y‖) +
              ‖β ((r : ℂ) + (tt y : ℂ) * I)‖ := by
            have hX : ‖Jk y * (p₀ + ρ₁ y)‖ ≤ ‖Jk y‖ * (‖p₀‖ + ‖ρ₁ y‖) := by
              rw [norm_mul]; gcongr; exact norm_add_le _ _
            have hYn : ‖Ef y * Jl y * (q₀ + ρ₂ y)‖ ≤ ‖Ef y‖ * ‖Jl y‖ * (‖q₀‖ + ‖ρ₂ y‖) := by
              rw [norm_mul, norm_mul]; gcongr; exact norm_add_le _ _
            have n1 := norm_add_le (Jk y * (p₀ + ρ₁ y) - Ef y * Jl y * (q₀ + ρ₂ y))
              (β ((r : ℂ) + (tt y : ℂ) * I))
            have n2 := norm_sub_le (Jk y * (p₀ + ρ₁ y)) (Ef y * Jl y * (q₀ + ρ₂ y))
            linarith
        _ ≤ (|c| ^ κ * y ^ k) * (‖p₀‖ + |C|) + eC * (|c| ^ lam * y ^ k) * (‖q₀‖ + |C|) +
              |Cβ| * y ^ k := by
            gcongr
            calc ‖β ((r : ℂ) + (tt y : ℂ) * I)‖ ≤ |Cβ| := hβy
              _ = |Cβ| * 1 := (mul_one _).symm
              _ ≤ |Cβ| * y ^ k := by gcongr
        _ ≤ K * y ^ k := by
            have : 0 ≤ |c| ^ κ * MP * y ^ k + eC * |c| ^ lam * MQ * y ^ k := by positivity
            simp only [K]; nlinarith
  -- choose the leading exponent `μ`
  have hSneg : ∀ ν ∈ Sx, ν < 0 := fun ν hν => by
    rcases Finset.mem_union.1 hν with h | h
    · exact hPneg ν h
    · exact hQneg ν h
  have hmemS : ∀ ν, (P.c ν ≠ 0 ∨ Q.c ν ≠ 0) → ν ∈ Sx := fun ν h => by
    by_contra hν
    have h1 : ν ∉ P.exps := fun h' => hν (Finset.mem_union_left _ h')
    have h2 : ν ∉ Q.exps := fun h' => hν (Finset.mem_union_right _ h')
    rcases h with h | h
    · exact h (cc_c_eq_zero P h1)
    · exact h (cc_c_eq_zero Q h2)
  obtain ⟨μ, hμS, ha, c₁, m, hc₁, hb⟩ : ∃ μ ∈ Sx, (∀ᶠ y : ℝ in atTop, ∀ ν ∈ Sx, ν < μ → B ν y = 0) ∧
      ∃ c₁ m : ℝ, 0 < c₁ ∧ ∀ᶠ y : ℝ in atTop, c₁ * y ^ (-m) ≤ ‖B μ y‖ := by
    by_cases hI : c' = 0 ∧ lam = κ
    · -- Case I
      have hQP : Q.c ≠ P.c := fun h => hcase ⟨hI.1, hI.2, h⟩
      obtain ⟨ν₀, hν₀⟩ := Function.ne_iff.1 hQP
      have hν₀S : ν₀ ∈ Sx := hmemS ν₀ (by
        by_contra h; push_neg at h; exact hν₀ (by rw [h.1, h.2]))
      set T := Sx.filter (fun ν ↦ P.c ν ≠ Q.c ν) with hT
      have hTne : T.Nonempty := ⟨ν₀, Finset.mem_filter.2 ⟨hν₀S, Ne.symm hν₀⟩⟩
      have hμT := T.min'_mem hTne
      have hEf1 : ∀ y, Ef y = 1 := fun y => by
        simp only [hEf, hu, hI.1]; simp [ee]
      have hBI : ∀ ν y, B ν y = Jk y * (P.c ν - Q.c ν) := fun ν y => by
        simp only [hB, hEf1, Jk, Jl, hI.2]; ring
      refine ⟨T.min' hTne, (Finset.mem_filter.1 hμT).1, Eventually.of_forall fun y ν hν hlt => ?_,
        |c| ^ κ * ‖P.c (T.min' hTne) - Q.c (T.min' hTne)‖, -κ, ?_, ?_⟩
      · have : ν ∉ T := fun h => absurd (T.min'_le ν h) (not_le.2 hlt)
        have hPQν : P.c ν = Q.c ν := by
          by_contra h; exact this (Finset.mem_filter.2 ⟨hν, h⟩)
        rw [hBI, hPQν, sub_self, mul_zero]
      · have := (Finset.mem_filter.1 hμT).2
        have : 0 < ‖P.c (T.min' hTne) - Q.c (T.min' hTne)‖ := norm_pos_iff.2 (sub_ne_zero.2 this)
        positivity
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [hBI, norm_mul, hJk y hy, neg_neg]; ring_nf; rfl
    · -- Case II
      obtain ⟨ν₀, hν₀⟩ : ∃ ν, P.c ν ≠ 0 ∨ Q.c ν ≠ 0 := by
        rcases hPQ with h | h
        · obtain ⟨ν, hν⟩ := Function.ne_iff.1 h; exact ⟨ν, Or.inl hν⟩
        · obtain ⟨ν, hν⟩ := Function.ne_iff.1 h; exact ⟨ν, Or.inr hν⟩
      set T := Sx.filter (fun ν ↦ P.c ν ≠ 0 ∨ Q.c ν ≠ 0) with hT
      have hTne : T.Nonempty := ⟨ν₀, Finset.mem_filter.2 ⟨hmemS ν₀ hν₀, hν₀⟩⟩
      have hμT := T.min'_mem hTne
      obtain ⟨c₁, m, hc₁, hlow⟩ := cc_lower (A := |c|) (cc := c ^ 2) (abs_pos.2 hcR) hc2 hun
        (Finset.mem_filter.1 hμT).2 hI Jk Jl hJk hJl (fun h y => by simp only [Jk, Jl, h])
      refine ⟨T.min' hTne, (Finset.mem_filter.1 hμT).1, Eventually.of_forall fun y ν hν hlt => ?_,
        c₁, m, hc₁, ?_⟩
      · have : ν ∉ T := fun h => absurd (T.min'_le ν h) (not_le.2 hlt)
        have h0 : P.c ν = 0 ∧ Q.c ν = 0 := by
          by_contra h; rw [not_and_or] at h
          exact this (Finset.mem_filter.2 ⟨hν, h⟩)
        simp only [hB, h0.1, h0.2, mul_zero, sub_zero]
      · filter_upwards [hlow] with y hy
        simpa only [hB, hEf] using hy
  -- the asymptotic estimate and the conclusion
  have hev := cc_asymp Sx hμS (hSneg μ hμS) e B R (fun y ↦ D ((r : ℂ) + (tt y : ℂ) * I)) hen hD ha hc₁ hb hC
  exact cc_to_sing (hSneg μ hμS) hc2 hev

/-! ### Helpers for row 9.6.1 -/

/-- The principal part `P⁻` (exponents `< 0`) of a finite exponential sum. -/
private noncomputable def swPrin (P : FinExpSum) : FinExpSum :=
  ⟨P.exps.filter (fun ν ↦ ν < 0), P.coeff, fun _ν hν => (Finset.mem_filter.1 hν).2.le⟩

/-- A finite exponential sum scaled by a constant. -/
private noncomputable def swScale (c : ℂ) (P : FinExpSum) : FinExpSum :=
  ⟨P.exps, fun ν ↦ c * P.coeff ν, P.exps_nonpos⟩

private lemma sw_ee_zero (τ : ℂ) : ee (((0 : ℝ) : ℂ) * τ) = 1 := by simp [ee]

private lemma sw_prin_c (P : FinExpSum) {ν : ℝ} (hν : ν < 0) : (swPrin P).c ν = P.c ν := by
  unfold FinExpSum.c swPrin
  simp only [Finset.mem_filter, hν, and_true]

private lemma sw_prin_neg (P : FinExpSum) : ∀ ν ∈ (swPrin P).exps, ν < 0 :=
  fun _ν hν => (Finset.mem_filter.1 hν).2

private lemma sw_eval_split (P : FinExpSum) (τ : ℂ) : P.eval τ = (swPrin P).eval τ + P.c 0 := by
  unfold FinExpSum.eval swPrin
  simp only
  rw [← Finset.sum_filter_add_sum_filter_not P.exps (fun ν ↦ ν < 0)]
  congr 1
  have hsub : P.exps.filter (fun ν ↦ ¬ ν < 0) ⊆ {0} := by
    intro ν hν
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hν
    have := P.exps_nonpos ν h1
    rw [Finset.mem_singleton]; linarith [not_lt.1 h2]
  unfold FinExpSum.c
  by_cases h0 : (0 : ℝ) ∈ P.exps
  · have : P.exps.filter (fun ν ↦ ¬ ν < 0) = {0} := by
      apply Finset.Subset.antisymm hsub
      rw [Finset.singleton_subset_iff, Finset.mem_filter]; exact ⟨h0, lt_irrefl 0⟩
    rw [this, Finset.sum_singleton, if_pos h0, sw_ee_zero, mul_one]
  · have : P.exps.filter (fun ν ↦ ¬ ν < 0) = ∅ := by
      apply Finset.subset_empty.1
      intro ν hν
      have := hsub hν; rw [Finset.mem_singleton] at this; subst this
      exact absurd (Finset.mem_filter.1 hν).1 h0
    rw [this, Finset.sum_empty, if_neg h0]

private lemma sw_scale_eval (c : ℂ) (P : FinExpSum) (τ : ℂ) : (swScale c P).eval τ = c * P.eval τ := by
  unfold FinExpSum.eval swScale; simp only; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Condition (iii) at `σ` in the form of the hypotheses of row 9.5.5. -/
private lemma sw_hyp {k : ℝ} {f : ℂ → ℂ} {σ : SL(2, ℤ)} {P : FinExpSum} (hP : CuspCondAt k f σ P) :
    ∃ (C ε y₀ : ℝ) (ρ : ℝ → ℂ), 0 < ε ∧ 1 ≤ y₀ ∧
      (∀ y : ℝ, y₀ ≤ y → ‖ρ y‖ ≤ C * Real.exp (-ε * y)) ∧
      ∀ y : ℝ, y₀ ≤ y →
        f (mob σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I)) =
          jAut σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) ^ (k : ℂ) *
            ((swPrin P).eval (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) + P.c 0 + ρ y) := by
  obtain ⟨C, ε, y₀, hε, hy₀, hb⟩ := hP
  set w : ℝ → ℂ := fun y ↦ -((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I
  refine ⟨C, ε, y₀, fun y ↦ slashR k f σ (w y) - P.eval (w y), hε, hy₀, fun y hy => ?_, fun y hy => ?_⟩
  · have := hb (w y) (by simpa [w] using hy)
    simpa [w] using this
  · have hy0 : 0 < y := by linarith
    have hj : jAut σ (w y) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [jAut, w] at this
      rcases this with h1 | h1
      · have h2 := congrArg Complex.re h; simp [jAut, w, h1] at h2
        have := σ.2; rw [Matrix.det_fin_two] at this; rw [h1, h2] at this; simp at this
      · linarith
    show f (mob σ (w y)) = jAut σ (w y) ^ (k : ℂ) * ((swPrin P).eval (w y) + P.c 0 +
      (slashR k f σ (w y) - P.eval (w y)))
    rw [sw_eval_split P (w y)]
    unfold slashR
    have hc : jAut σ (w y) ^ (k : ℂ) * jAut σ (w y) ^ (-(k : ℂ)) = 1 := by
      rw [Complex.cpow_neg, mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hj))]
    linear_combination (-f (mob σ (w y))) * hc

private lemma sw_mul10 (g A : SL(2, ℤ)) : (g * A) 1 0 = g 1 0 * A 0 0 + g 1 1 * A 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sw_mul00 (g A : SL(2, ℤ)) : (g * A) 0 0 = g 0 0 * A 0 0 + g 0 1 * A 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Some `g ∈ Γ` moves the cusp `A₀∞` into the interval `(a, b)`. -/
private lemma sw_find {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) (A₀ : SL(2, ℤ)) {a b : ℝ}
    (hab : a < b) :
    ∃ g ∈ Γ, (((g * A₀) 1 0 : ℤ) : ℝ) ≠ 0 ∧
      (((g * A₀) 0 0 : ℤ) : ℝ) / (((g * A₀) 1 0 : ℤ) : ℝ) ∈ Ioo a b := by
  obtain ⟨-, hb, hc⟩ := finiteIndex_orbit_dense hΓ
  have key : ∃ g ∈ hatGamma Γ, (((g * A₀) 1 0 : ℤ) : ℝ) ≠ 0 ∧
      (((g * A₀) 0 0 : ℤ) : ℝ) / (((g * A₀) 1 0 : ℤ) : ℝ) ∈ Ioo a b := by
    by_cases hA : A₀ 1 0 = 0
    · obtain ⟨g, hg, hne, hmem⟩ := hc hab
      have hdet : A₀ 0 0 * A₀ 1 1 = 1 := by
        have := A₀.2; rw [Matrix.det_fin_two, hA] at this; linarith
      have h00 : (A₀ 0 0 : ℝ) ≠ 0 := by
        intro h; have : A₀ 0 0 = 0 := by exact_mod_cast h
        rw [this, zero_mul] at hdet; exact zero_ne_one hdet
      refine ⟨g, hg, ?_, ?_⟩
      · rw [sw_mul10, hA]; push_cast; simpa using mul_ne_zero hne h00
      · rw [sw_mul10, sw_mul00, hA]; push_cast; simp only [mul_zero, add_zero]
        rwa [mul_div_mul_right _ _ h00]
    · set x : ℚ := (A₀ 0 0 : ℚ) / (A₀ 1 0 : ℚ)
      obtain ⟨g, hg, hne, hmem⟩ := hb x hab
      have hA' : (A₀ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hA
      have hx : (x : ℝ) = (A₀ 0 0 : ℝ) / (A₀ 1 0 : ℝ) := by simp [x]
      rw [hx] at hne hmem
      have h10 : (((g * A₀) 1 0 : ℤ) : ℝ) = (A₀ 1 0 : ℝ) * ((g 1 0 : ℝ) * ((A₀ 0 0 : ℝ) / (A₀ 1 0 : ℝ)) +
          (g 1 1 : ℝ)) := by
        rw [sw_mul10]; push_cast; field_simp
      refine ⟨g, hg, by rw [h10]; exact mul_ne_zero hA' hne, ?_⟩
      have h00 : (((g * A₀) 0 0 : ℤ) : ℝ) = (A₀ 1 0 : ℝ) * ((g 0 0 : ℝ) * ((A₀ 0 0 : ℝ) / (A₀ 1 0 : ℝ)) +
          (g 0 1 : ℝ)) := by
        rw [sw_mul00]; push_cast; field_simp
      rw [h00, h10, mul_div_mul_left _ _ hA']
      simpa [mobReal] using hmem
  obtain ⟨g, hg, hne, hmem⟩ := key
  rcases hg with hg | hg
  · exact ⟨g, hg, hne, hmem⟩
  · refine ⟨-g, hg, ?_, ?_⟩
    · rw [neg_mul]; simpa using hne
    · rw [neg_mul]; simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg,
        neg_div_neg_eq]; exact hmem

/-- Comparison at one cusp `σ` (row 9.5.5 with `c' = 0`, `β = 0`) for two expansions. -/
private lemma sw_compare {k₁ k₂ : ℝ} {f₁ f₂ : ℂ → ℂ} {σ : SL(2, ℤ)} (hσ : σ 1 0 ≠ 0)
    {P Q : FinExpSum} (hP : CuspCondAt k₁ f₁ σ P) (hQ : CuspCondAt k₂ f₂ σ Q)
    (hPQ : (swPrin P).c ≠ 0 ∨ (swPrin Q).c ≠ 0)
    (hns : ¬ HasExpSingAt (fun τ ↦ f₁ τ - f₂ τ) ((σ 0 0 : ℝ) / (σ 1 0 : ℝ))) :
    k₂ = k₁ ∧ (swPrin Q).c = (swPrin P).c := by
  obtain ⟨C₁, ε₁, y₁, ρ₁, hε₁, hy₁, hρ₁, hΦ₁⟩ := sw_hyp hP
  obtain ⟨C₂, ε₂, y₂, ρ₂, hε₂, hy₂, hρ₂, hΦ₂⟩ := sw_hyp hQ
  set C := max (max C₁ C₂) 0
  set ε := min ε₁ ε₂
  set y₀ := max y₁ y₂
  have hρb : ∀ (Ci εi : ℝ) (ρ : ℝ → ℂ) (yi : ℝ), εi ≥ ε → Ci ≤ C → yi ≤ y₀ →
      (∀ y, yi ≤ y → ‖ρ y‖ ≤ Ci * Real.exp (-εi * y)) → ∀ y, y₀ ≤ y →
        ‖ρ y‖ ≤ C * Real.exp (-ε * y) := by
    intro Ci εi ρ yi hεi hCi hyi hb y hy
    have hy0 : 0 ≤ y := by
      have : 1 ≤ y₀ := le_trans hy₁ (le_max_left _ _)
      linarith
    refine (hb y (le_trans hyi hy)).trans ?_
    have he : Real.exp (-εi * y) ≤ Real.exp (-ε * y) := Real.exp_le_exp.2 (by nlinarith)
    have hC0 : 0 ≤ C := le_max_right _ _
    calc Ci * Real.exp (-εi * y) ≤ max Ci 0 * Real.exp (-εi * y) := by
          gcongr; exact le_max_left _ _
      _ ≤ C * Real.exp (-ε * y) := by
          gcongr
          exact max_le hCi hC0
  have h := (cusp_comparison σ hσ k₁ k₂ 0).2 f₁ f₂ (fun _ ↦ 0) (swPrin P) (swPrin Q) (P.c 0) (Q.c 0)
    ρ₁ ρ₂ C ε y₀ (sw_prin_neg P) (sw_prin_neg Q) (lt_min hε₁ hε₂)
    (lt_of_lt_of_le one_pos (le_trans hy₁ (le_max_left _ _)))
    (fun y hy => ⟨hρb C₁ ε₁ ρ₁ y₁ (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_max_left _ _) hρ₁ y hy,
      hρb C₂ ε₂ ρ₂ y₂ (min_le_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_max_right _ _) hρ₂ y hy⟩)
    (fun y hy => ⟨hΦ₁ y (le_trans (le_max_left _ _) hy), hΦ₂ y (le_trans (le_max_right _ _) hy)⟩)
    ⟨0, 1, one_pos, fun t _ _ => by simp⟩ hPQ
  rcases h with h | h
  · exfalso; apply hns
    obtain ⟨η, t₀, hη, ht₀, hh⟩ := h
    refine ⟨η, t₀, hη, ht₀, fun t ht htt => ?_⟩
    have := hh t ht htt
    simpa [ee] using this
  · exact ⟨h.2.1, h.2.2⟩

/-! ### Proof of row 9.5.6 (`p8:thm:gor1`): transport, uniqueness and comparison -/

private lemma rc_uhp_open : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im

/-- `F ‖ (γ A) = λ(γ) (j(γA,τ)^{-w} j(γ,Aτ)^w j(A,τ)^w) (F ‖ A)` for `γ ∈ Γ`. -/
private lemma rc_slash_mul {w : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : HasWeightMultiplier w Γ lam F) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (A : SL(2, ℤ)) {τ : ℂ}
    (hτ : τ ∈ uhp) :
    slashR w F (γ * A) τ = lam γ * (jAut (γ * A) τ ^ (-(w : ℂ)) * jAut γ (mob A τ) ^ (w : ℂ) *
      jAut A τ ^ (w : ℂ)) * slashR w F A τ := by
  have hτ' := mob_mem A hτ
  have h1 := (hF γ hγ).2 (mob A τ) hτ'
  unfold slashR at h1 ⊢
  have hj0 := jAut_ne_zero γ hτ'
  have hjγ := jAut_ne_zero A hτ
  have hc : ∀ z : ℂ, z ≠ 0 → z ^ (-(w : ℂ)) * z ^ (w : ℂ) = 1 := fun z hz => by
    rw [Complex.cpow_neg, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hz))]
  have hF0 : F (mob γ (mob A τ)) = lam γ * F (mob A τ) * jAut γ (mob A τ) ^ (w : ℂ) := by
    rw [← h1]; linear_combination (-F (mob γ (mob A τ))) * hc _ hj0
  rw [(r3_mob_mul γ A hτ).1, hF0]
  linear_combination (-(lam γ * F (mob A τ) * jAut γ (mob A τ) ^ (w : ℂ) *
    jAut (γ * A) τ ^ (-(w : ℂ)))) * hc _ hjγ

/-- `c^{-w} a^w b^w` takes finitely many values when `c² = (ab)²`. -/
private lemma rc_cpow_fin {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsq : c ^ 2 = (a * b) ^ 2) (w : ℝ) :
    ∃ n : ℤ, n ∈ Finset.Icc (-3 : ℤ) 3 ∧
      c ^ (-(w : ℂ)) * a ^ (w : ℂ) * b ^ (w : ℂ) = cexp (w * n * (π * I)) := by
  set L := -Complex.log c + Complex.log a + Complex.log b with hL
  have hexpL : cexp L = c⁻¹ * a * b := by
    rw [hL, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_log ha,
      Complex.exp_log hb, Complex.exp_log hc]
  have h2 : cexp (2 * L) = 1 := by
    rw [show (2 : ℂ) * L = ((2 : ℕ) : ℂ) * L by norm_num, Complex.exp_nat_mul, hexpL]
    field_simp
    rw [hsq, mul_pow]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have hLn : L = n * (π * I) := by linear_combination hn / 2
  refine ⟨n, ?_, ?_⟩
  · have him : -c.arg + a.arg + b.arg = n * π := by
      have := congrArg Complex.im hLn
      simpa [hL, Complex.log_im] using this
    have h1 := Complex.neg_pi_lt_arg a; have h2 := Complex.arg_le_pi a
    have h3 := Complex.neg_pi_lt_arg b; have h4 := Complex.arg_le_pi b
    have h5 := Complex.neg_pi_lt_arg c; have h6 := Complex.arg_le_pi c
    have hpi := Real.pi_pos
    have hk1 : (n : ℝ) < 4 := by nlinarith
    have hk2 : (-4 : ℝ) < n := by nlinarith
    have : n < 4 := by exact_mod_cast hk1
    have : -4 < n := by exact_mod_cast hk2
    simp only [Finset.mem_Icc]
    omega
  · rw [Complex.cpow_def_of_ne_zero hc, Complex.cpow_def_of_ne_zero ha,
      Complex.cpow_def_of_ne_zero hb, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (w : ℂ) * hLn

/-- The transport factor does not depend on `τ`. -/
private lemma rc_factor_const (γ A : SL(2, ℤ)) (w : ℝ) {τ : ℂ} (hτ : τ ∈ uhp) :
    jAut (γ * A) τ ^ (-(w : ℂ)) * jAut γ (mob A τ) ^ (w : ℂ) * jAut A τ ^ (w : ℂ) =
      jAut (γ * A) I ^ (-(w : ℂ)) * jAut γ (mob A I) ^ (w : ℂ) * jAut A I ^ (w : ℂ) := by
  set c : ℂ → ℂ := fun τ ↦
    jAut (γ * A) τ ^ (-(w : ℂ)) * jAut γ (mob A τ) ^ (w : ℂ) * jAut A τ ^ (w : ℂ) with hcdef
  have hcc : ContinuousOn c uhp := by
    intro τ hτ
    refine ContinuousAt.continuousWithinAt ?_
    refine ((((differentiableAt_jAut_cpow (γ * A) _ hτ).continuousAt).mul ?_).mul
      (differentiableAt_jAut_cpow A _ hτ).continuousAt)
    exact ((differentiableAt_jAut_cpow γ _ (mob_mem A hτ)).comp τ
      (hasDerivAt_mob A hτ).differentiableAt).continuousAt
  set T : Set ℂ := (fun n : ℤ ↦ cexp (w * n * (π * I))) '' ((Finset.Icc (-3 : ℤ) 3 : Finset ℤ) : Set ℤ)
  have hTf : T.Finite := (Finset.finite_toSet _).image _
  have hcT : MapsTo c uhp T := by
    intro τ hτ
    have hz := mob_mem A hτ
    have hsq' : jAut (γ * A) τ ^ 2 = (jAut γ (mob A τ) * jAut A τ) ^ 2 := by
      rw [(r3_mob_mul γ A hτ).2]
    obtain ⟨n, hn, he⟩ := rc_cpow_fin (jAut_ne_zero γ hz) (jAut_ne_zero A hτ)
      (jAut_ne_zero _ hτ) hsq' w
    exact ⟨n, hn, he.symm⟩
  have : Finite T := hTf.to_subtype
  have hI : (I : ℂ) ∈ uhp := show (0 : ℝ) < I.im by simp
  exact (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected.constant_of_mapsTo
    (isDiscrete_iff_discreteTopology.2 inferInstance) hcc hcT hτ hI

/-- The transport constant `X(γ, A)` (weight `w`). -/
private noncomputable def rcX (w : ℝ) (γ A : SL(2, ℤ)) : ℂ :=
  jAut (γ * A) I ^ (-(w : ℂ)) * jAut γ (mob A I) ^ (w : ℂ) * jAut A I ^ (w : ℂ)

private lemma rcX_ne (w : ℝ) (γ A : SL(2, ℤ)) : rcX w γ A ≠ 0 := by
  have hI : (I : ℂ) ∈ uhp := show (0 : ℝ) < I.im by simp
  unfold rcX
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    exact Complex.cpow_ne_zero_iff.2 (Or.inl (jAut_ne_zero _ (by first | exact hI | exact mob_mem A hI)))

private lemma rc_transport {w : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : HasWeightMultiplier w Γ lam F) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (A : SL(2, ℤ)) :
    ∀ τ ∈ uhp, slashR w F (γ * A) τ = lam γ * rcX w γ A * slashR w F A τ := fun τ hτ => by
  rw [rc_slash_mul hF hγ A hτ, rc_factor_const γ A w hτ]; rfl

private lemma rc_scale_cusp {w : ℝ} {F : ℂ → ℂ} {A B : SL(2, ℤ)} {P : FinExpSum} {c : ℂ}
    (hP : CuspCondAt w F A P) (hrel : ∀ τ ∈ uhp, slashR w F B τ = c * slashR w F A τ) :
    CuspCondAt w F B (swScale c P) := by
  obtain ⟨C, ε, y₀, hε, hy₀, hb⟩ := hP
  refine ⟨‖c‖ * C, ε, y₀, hε, hy₀, fun τ hτ => ?_⟩
  have hτu : τ ∈ uhp := show 0 < τ.im by linarith
  rw [hrel τ hτu, sw_scale_eval, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb τ hτ) (norm_nonneg _)

private lemma rc_prin_scale (c : ℂ) (P : FinExpSum) {ν : ℝ} (hν : ν < 0) :
    (swPrin (swScale c P)).c ν = c * P.c ν := by
  rw [sw_prin_c _ hν]
  unfold FinExpSum.c swScale
  split_ifs <;> simp

/-- The difference of two finite exponential sums. -/
private noncomputable def rcSub (P Q : FinExpSum) : FinExpSum :=
  ⟨P.exps ∪ Q.exps, fun ν ↦ P.c ν - Q.c ν, fun ν hν ↦ by
    rcases Finset.mem_union.1 hν with h | h
    · exact P.exps_nonpos ν h
    · exact Q.exps_nonpos ν h⟩

private lemma rc_sub_eval (P Q : FinExpSum) (τ : ℂ) :
    (rcSub P Q).eval τ = P.eval τ - Q.eval τ := by
  rw [cc_eval P (Finset.subset_union_left (s₂ := Q.exps)) τ,
    cc_eval Q (Finset.subset_union_right (s₁ := P.exps)) τ, ← Finset.sum_sub_distrib]
  unfold FinExpSum.eval rcSub
  exact Finset.sum_congr rfl fun ν _ => by ring

private lemma rc_sub_c (P Q : FinExpSum) (ν : ℝ) : (rcSub P Q).c ν = P.c ν - Q.c ν := by
  show (if ν ∈ P.exps ∪ Q.exps then P.c ν - Q.c ν else 0) = P.c ν - Q.c ν
  split_ifs with h
  · rfl
  · have h1 : ν ∉ P.exps := fun h' => h (Finset.mem_union_left _ h')
    have h2 : ν ∉ Q.exps := fun h' => h (Finset.mem_union_right _ h')
    rw [cc_c_eq_zero P h1, cc_c_eq_zero Q h2, sub_zero]

/-- Condition (iii) for a difference. -/
private lemma rc_cusp_sub {w : ℝ} {F G : ℂ → ℂ} {A : SL(2, ℤ)} {P Q : FinExpSum}
    (hP : CuspCondAt w F A P) (hQ : CuspCondAt w G A Q) :
    CuspCondAt w (fun z ↦ F z - G z) A (rcSub P Q) := by
  obtain ⟨C₁, ε₁, y₁, hε₁, hy₁, hb₁⟩ := hP
  obtain ⟨C₂, ε₂, y₂, hε₂, hy₂, hb₂⟩ := hQ
  refine ⟨|C₁| + |C₂|, min ε₁ ε₂, max y₁ y₂, lt_min hε₁ hε₂, le_trans hy₁ (le_max_left _ _),
    fun τ hτ => ?_⟩
  have h1 := hb₁ τ (le_trans (le_max_left _ _) hτ)
  have h2 := hb₂ τ (le_trans (le_max_right _ _) hτ)
  have hv : 0 ≤ τ.im := by linarith [le_trans hy₁ (le_max_left y₁ y₂)]
  have he1 : Real.exp (-ε₁ * τ.im) ≤ Real.exp (-min ε₁ ε₂ * τ.im) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left ε₁ ε₂])
  have he2 : Real.exp (-ε₂ * τ.im) ≤ Real.exp (-min ε₁ ε₂ * τ.im) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right ε₁ ε₂])
  have hs : slashR w (fun z ↦ F z - G z) A τ = slashR w F A τ - slashR w G A τ := by
    unfold slashR; ring
  rw [hs, rc_sub_eval]
  calc ‖slashR w F A τ - slashR w G A τ - (P.eval τ - Q.eval τ)‖
      = ‖(slashR w F A τ - P.eval τ) - (slashR w G A τ - Q.eval τ)‖ := by ring_nf
    _ ≤ ‖slashR w F A τ - P.eval τ‖ + ‖slashR w G A τ - Q.eval τ‖ := norm_sub_le _ _
    _ ≤ |C₁| * Real.exp (-min ε₁ ε₂ * τ.im) + |C₂| * Real.exp (-min ε₁ ε₂ * τ.im) := by
        gcongr
        · exact h1.trans (mul_le_mul (le_abs_self _) he1 (by positivity) (abs_nonneg _))
        · exact h2.trans (mul_le_mul (le_abs_self _) he2 (by positivity) (abs_nonneg _))
    _ = _ := by ring

/-- Uniqueness of the finite sum of condition (iii). -/
private lemma rc_unique {w : ℝ} {F : ℂ → ℂ} {A : SL(2, ℤ)} {P P' : FinExpSum}
    (hP : CuspCondAt w F A P) (hP' : CuspCondAt w F A P') : P.c = P'.c := by
  obtain ⟨C, ε, y₀, hε, -, hb⟩ := rc_cusp_sub hP hP'
  have hz : ∀ τ : ℂ, y₀ ≤ τ.im → ‖(rcSub P P').eval τ‖ ≤ C * Real.exp (-ε * τ.im) := by
    intro τ hτ
    have := hb τ hτ
    have h0 : slashR w (fun z ↦ F z - F z) A τ = 0 := by simp [slashR]
    rwa [h0, zero_sub, norm_neg] at this
  have := singularPart_unique_exponents.1 (rcSub P P') hε hz
  funext ν
  by_cases hν : ν ∈ (rcSub P P').exps
  · have h1 := this ν hν
    have h2 := rc_sub_c P P' ν
    unfold FinExpSum.c at h2
    rw [if_pos hν] at h2
    exact sub_eq_zero.1 (h2 ▸ h1 ▸ rfl)
  · have h1 : ν ∉ P.exps := fun h' => hν (Finset.mem_union_left _ h')
    have h2 : ν ∉ P'.exps := fun h' => hν (Finset.mem_union_right _ h')
    rw [cc_c_eq_zero P h1, cc_c_eq_zero P' h2]

/-- A function with a non-zero singular part is not zero. -/
private lemma rc_ne_zero {w : ℝ} {F : ℂ → ℂ} {A : SL(2, ℤ)} {P : FinExpSum}
    (hP : CuspCondAt w F A P) {ν : ℝ} (hν : P.c ν ≠ 0) : ∃ τ ∈ uhp, F τ ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨C, ε, y₀, hε, hy₀, hb⟩ := hP
  have hz : ∀ τ : ℂ, y₀ ≤ τ.im → ‖P.eval τ‖ ≤ C * Real.exp (-ε * τ.im) := by
    intro τ hτ
    have hτu : τ ∈ uhp := show 0 < τ.im by linarith
    have := hb τ hτ
    have h0 : slashR w F A τ = 0 := by unfold slashR; rw [h _ (mob_mem A hτu), mul_zero]
    rwa [h0, zero_sub, norm_neg] at this
  have := singularPart_unique_exponents.1 P hε hz
  apply hν
  unfold FinExpSum.c
  split_ifs with h1
  · exact this ν h1
  · rfl

private lemma rc_rb_neg {F h : ℂ → ℂ} {r : ℝ} (hb : RadiallyBoundedAt (fun τ ↦ F τ - h τ) r) :
    RadiallyBoundedAt (fun τ ↦ h τ - F τ) r := by
  obtain ⟨C, t₀, ht₀, hC⟩ := hb
  exact ⟨C, t₀, ht₀, fun t h1 h2 => by rw [norm_sub_rev]; exact hC t h1 h2⟩

/-- Row 9.5.5 at one cusp `σ`, in the form `(∗)` of the proof of row 9.5.6. -/
private lemma rc_star {k₁ k₂ c' : ℝ} {f₁ f₂ β : ℂ → ℂ} {σ : SL(2, ℤ)} (hσ : σ 1 0 ≠ 0)
    {P Q : FinExpSum} (hP : CuspCondAt k₁ f₁ σ P) (hQ : CuspCondAt k₂ f₂ σ Q)
    (hβ : RadiallyBoundedAt β ((σ 0 0 : ℝ) / (σ 1 0 : ℝ)))
    (hPQ : (swPrin P).c ≠ 0 ∨ (swPrin Q).c ≠ 0)
    (hns : ¬ HasExpSingAt (fun τ ↦ f₁ τ - ee ((c' : ℂ) * τ) * f₂ τ + β τ)
      ((σ 0 0 : ℝ) / (σ 1 0 : ℝ))) :
    c' = 0 ∧ k₂ = k₁ ∧ (swPrin Q).c = (swPrin P).c := by
  obtain ⟨C₁, ε₁, y₁, ρ₁, hε₁, hy₁, hρ₁, hΦ₁⟩ := sw_hyp hP
  obtain ⟨C₂, ε₂, y₂, ρ₂, hε₂, hy₂, hρ₂, hΦ₂⟩ := sw_hyp hQ
  set C := max (max C₁ C₂) 0
  set ε := min ε₁ ε₂
  set y₀ := max y₁ y₂
  have hρb : ∀ (Ci εi : ℝ) (ρ : ℝ → ℂ) (yi : ℝ), εi ≥ ε → Ci ≤ C → yi ≤ y₀ →
      (∀ y, yi ≤ y → ‖ρ y‖ ≤ Ci * Real.exp (-εi * y)) → ∀ y, y₀ ≤ y →
        ‖ρ y‖ ≤ C * Real.exp (-ε * y) := by
    intro Ci εi ρ yi hεi hCi hyi hb y hy
    have hy0 : 0 ≤ y := by
      have : 1 ≤ y₀ := le_trans hy₁ (le_max_left _ _)
      linarith
    refine (hb y (le_trans hyi hy)).trans ?_
    have he : Real.exp (-εi * y) ≤ Real.exp (-ε * y) := Real.exp_le_exp.2 (by nlinarith)
    have hC0 : 0 ≤ C := le_max_right _ _
    calc Ci * Real.exp (-εi * y) ≤ max Ci 0 * Real.exp (-εi * y) := by
          gcongr; exact le_max_left _ _
      _ ≤ C * Real.exp (-ε * y) := by
          gcongr
          exact max_le hCi hC0
  have h := (cusp_comparison σ hσ k₁ k₂ c').2 f₁ f₂ β (swPrin P) (swPrin Q) (P.c 0) (Q.c 0)
    ρ₁ ρ₂ C ε y₀ (sw_prin_neg P) (sw_prin_neg Q) (lt_min hε₁ hε₂)
    (lt_of_lt_of_le one_pos (le_trans hy₁ (le_max_left _ _)))
    (fun y hy => ⟨hρb C₁ ε₁ ρ₁ y₁ (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_max_left _ _) hρ₁ y hy,
      hρb C₂ ε₂ ρ₂ y₂ (min_le_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_max_right _ _) hρ₂ y hy⟩)
    (fun y hy => ⟨hΦ₁ y (le_trans (le_max_left _ _) hy), hΦ₂ y (le_trans (le_max_right _ _) hy)⟩)
    hβ hPQ
  rcases h with h | h
  · exact absurd h hns
  · exact h

private lemma rc_mulT (σ : SL(2, ℤ)) (m : ℤ) :
    (σ * ModularGroup.T ^ m) 1 0 = σ 1 0 ∧ (σ * ModularGroup.T ^ m) 0 0 = σ 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_T_zpow]

/-- Iterating the parabolic element at `σ∞` moves any cusp into a neighbourhood of `σ∞`. -/
private lemma rc_iter (σ B : SL(2, ℤ)) (hσ : (σ 1 0 : ℝ) ≠ 0) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (hI : (σ 0 0 : ℝ) / (σ 1 0 : ℝ) ∈ Ioo a b) :
    ∃ k : ℤ, (((σ * ModularGroup.T ^ n * σ⁻¹) ^ k * B) 1 0 : ℝ) ≠ 0 ∧
      ((((σ * ModularGroup.T ^ n * σ⁻¹) ^ k * B) 0 0 : ℝ) /
        (((σ * ModularGroup.T ^ n * σ⁻¹) ^ k * B) 1 0 : ℝ)) ∈ Ioo a b := by
  set π' := σ * ModularGroup.T ^ n * σ⁻¹
  have hIo : Ioo a b ∈ 𝓝 ((σ 0 0 : ℝ) / (σ 1 0 : ℝ)) := Ioo_mem_nhds hI.1 hI.2
  have hdet : (B 0 0 : ℝ) * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have := B.2; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  by_cases hB : (B 1 0 : ℝ) = 0
  · have hB0 : (B 0 0 : ℝ) ≠ 0 := by intro h; rw [h, hB] at hdet; simp at hdet
    obtain ⟨hne, hlim⟩ := ratio_iter_tendsto σ hσ hn
    obtain ⟨k, hk1, hk2⟩ := (hne.and (hlim hIo)).exists
    refine ⟨k, ?_, ?_⟩
    · rw [sw_mul10]; push_cast; rw [hB, mul_zero, add_zero]; exact mul_ne_zero hk1 hB0
    · rw [sw_mul10, sw_mul00]; push_cast; rw [hB, mul_zero, add_zero, mul_zero, add_zero,
        mul_div_mul_right _ _ hB0]
      exact hk2
  · by_cases hy : (B 0 0 : ℝ) / (B 1 0 : ℝ) = (σ 0 0 : ℝ) / (σ 1 0 : ℝ)
    · refine ⟨0, ?_, ?_⟩
      · simpa using hB
      · simpa [hy] using hI
    · obtain ⟨hne, hlim⟩ := mob_iter_tendsto σ hσ hn hy
      obtain ⟨k, hk1, hk2⟩ := (hne.and (hlim hIo)).exists
      have h10 : (((π' ^ k * B) 1 0 : ℤ) : ℝ) = (B 1 0 : ℝ) * (((π' ^ k) 1 0 : ℝ) *
          ((B 0 0 : ℝ) / (B 1 0 : ℝ)) + ((π' ^ k) 1 1 : ℝ)) := by
        rw [sw_mul10]; push_cast; field_simp
      refine ⟨k, by rw [h10]; exact mul_ne_zero hB hk1, ?_⟩
      have h00 : (((π' ^ k * B) 0 0 : ℤ) : ℝ) = (B 1 0 : ℝ) * (((π' ^ k) 0 0 : ℝ) *
          ((B 0 0 : ℝ) / (B 1 0 : ℝ)) + ((π' ^ k) 0 1 : ℝ)) := by
        rw [sw_mul00]; push_cast; field_simp
      rw [h00, h10, mul_div_mul_left _ _ hB]
      exact hk2

private lemma rc_rat (A : SL(2, ℤ)) :
    ((((A 0 0 : ℚ) / (A 1 0 : ℚ) : ℚ)) : ℝ) = (A 0 0 : ℝ) / (A 1 0 : ℝ) := by
  push_cast; rfl

private lemma rc_wirt_sub {F G : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ)
    (hG : DifferentiableAt ℝ G τ) :
    LerchSums.wirtingerUBar (fun z ↦ F z - G z) τ =
      LerchSums.wirtingerUBar F τ - LerchSums.wirtingerUBar G τ := by
  unfold LerchSums.wirtingerUBar
  rw [show (fun z ↦ F z - G z) = F - G from rfl, fderiv_sub hF hG]
  simp only [ContinuousLinearMap.sub_apply]
  ring

/-- The core of row 9.5.6: if `D = h - e(c'τ) g` has no exponential singularity at the rationals
of `(a, b)`, a contradiction follows (Steps A–D of `p8:thm:gor1`). -/
private lemma rc_main {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ} (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ v)
    (hxi : ∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) F τ ≠ 0) {h : ℂ → ℂ}
    (hFh : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - h τ) r)
    {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ}
    (hg : WeaklyHolomorphicForm lam Γ' vg g) (c' : ℝ) {a b : ℝ} (hab : a < b)
    (hno : ∀ r : ℚ, (r : ℝ) ∈ Ioo a b →
      ¬ HasExpSingAt (fun τ ↦ h τ - ee ((c' : ℂ) * τ) * g τ) r) : False := by
  -- row 9.4.6 at weight `κ = k2/2`
  have e1 : 2 - ((4 - k2 : ℤ) : ℝ) / 2 = (k2 : ℝ) / 2 := by push_cast; ring
  have key : ∀ {Γ₁ : Subgroup SL(2, ℤ)} {v₁ : SL(2, ℤ) → ℂ} {H : ℂ → ℂ}, Γ₁.FiniteIndex →
      H ∈ harmonicSpace ((k2 : ℝ) / 2) Γ₁ v₁ → (∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) H τ ≠ 0) →
      ∃ (A : SL(2, ℤ)) (P : FinExpSum), CuspCondAt ((k2 : ℝ) / 2) H A P ∧
        ∃ ν ∈ P.exps, ν < 0 ∧ P.coeff ν ≠ 0 := by
    intro Γ₁ v₁ H h1 h2 h3
    rw [← e1] at h2 h3 ⊢
    exact nontrivial_principal_part_of_nontrivial_shadow (by omega) h1 h2 h3
  generalize (k2 : ℝ) / 2 = κ at hF hxi key
  have hFs := hF.1
  have hFw := hF.2.1
  have hFΔ := hF.2.2.1
  have hgw := hg.2.2.1
  have hΓ' := hg.1
  set Γs := Γ ⊓ Γ' with hΓsdef
  have hΓs : Γs.FiniteIndex := inferInstance
  -- (∗) and the equality of principal parts on `(a, b)`
  have hstar : ∀ A : SL(2, ℤ), A 1 0 ≠ 0 → (A 0 0 : ℝ) / (A 1 0 : ℝ) ∈ Ioo a b →
      ∀ P Q : FinExpSum, CuspCondAt κ F A P → CuspCondAt lam g A Q →
        ((swPrin P).c ≠ 0 ∨ (swPrin Q).c ≠ 0) →
        c' = 0 ∧ lam = κ ∧ (swPrin Q).c = (swPrin P).c := by
    intro A hA hAI P Q hP hQ hPQ
    have hb := rc_rb_neg (hFh ((A 0 0 : ℚ) / (A 1 0 : ℚ)))
    rw [rc_rat] at hb
    refine rc_star hA hP hQ hb hPQ ?_
    have := hno ((A 0 0 : ℚ) / (A 1 0 : ℚ)) (by rw [rc_rat]; exact hAI)
    rw [rc_rat] at this
    have hfun : (fun τ ↦ F τ - ee ((c' : ℂ) * τ) * g τ + (h τ - F τ)) =
        fun τ ↦ h τ - ee ((c' : ℂ) * τ) * g τ := by funext τ; ring
    rw [hfun]; exact this
  have hPQeq : ∀ A : SL(2, ℤ), A 1 0 ≠ 0 → (A 0 0 : ℝ) / (A 1 0 : ℝ) ∈ Ioo a b →
      ∀ P Q : FinExpSum, CuspCondAt κ F A P → CuspCondAt lam g A Q →
        (swPrin Q).c = (swPrin P).c := by
    intro A hA hAI P Q hP hQ
    by_cases hPQ : (swPrin P).c ≠ 0 ∨ (swPrin Q).c ≠ 0
    · exact (hstar A hA hAI P Q hP hQ hPQ).2.2
    · push Not at hPQ; rw [hPQ.1, hPQ.2]
  -- Step A
  obtain ⟨A₀, P₀, hP₀, ν₀, hν₀, hν₀neg, hc₀⟩ := key hΓ hF hxi
  have hc₀' : P₀.c ν₀ ≠ 0 := by unfold FinExpSum.c; simpa [hν₀] using hc₀
  have hvne : ∀ γ ∈ Γ, v γ ≠ 0 := fun γ hγ h => by
    have := (hFw γ hγ).1; rw [h, norm_zero] at this; exact zero_ne_one this
  have hFtr : ∀ g₁ ∈ Γ, CuspCondAt κ F (g₁ * A₀) (swScale (v g₁ * rcX κ g₁ A₀) P₀) :=
    fun g₁ hg₁ => rc_scale_cusp hP₀ (rc_transport hFw hg₁ A₀)
  have hFtr0 : ∀ g₁ ∈ Γ, (swPrin (swScale (v g₁ * rcX κ g₁ A₀) P₀)).c ν₀ ≠ 0 :=
    fun g₁ hg₁ => by
      rw [rc_prin_scale _ _ hν₀neg]
      exact mul_ne_zero (mul_ne_zero (hvne g₁ hg₁) (rcX_ne _ _ _)) hc₀'
  have hint : ∀ {A : SL(2, ℤ)}, (((A 1 0 : ℤ) : ℝ) ≠ 0) → A 1 0 ≠ 0 := fun hA h =>
    hA (by rw [h]; simp)
  -- Step B
  obtain ⟨g₀, hg₀, hσ, hσI⟩ := sw_find hΓs A₀ hab
  obtain ⟨-, -, Qσ, -, -, -, hQσ⟩ := weaklyHolomorphic_cusp_expansion hg (g₀ * A₀)
  obtain ⟨hc', hlam, hQPσ⟩ := hstar _ (hint hσ) hσI _ _ (hFtr g₀ hg₀.1) hQσ
    (Or.inl fun h => hFtr0 g₀ hg₀.1 (by rw [h]; rfl))
  rw [hlam] at hgw hQσ hg hPQeq
  -- `F ≠ 0` and `g ≠ 0`
  obtain ⟨τ₀, hτ₀, hFτ₀⟩ := rc_ne_zero hP₀ hc₀'
  obtain ⟨τ₁, hτ₁, hgτ₁⟩ := rc_ne_zero hQσ (ν := ν₀) (by
    rw [← sw_prin_c _ hν₀neg, hQPσ]; exact hFtr0 g₀ hg₀.1)
  -- the two multipliers satisfy the same cocycle relation
  have hmul : ∀ α ∈ Γs, ∀ β ∈ Γs, v α = vg α → v β = vg β → v (α * β) = vg (α * β) := by
    intro α hα β hβ hEα hEβ
    have hF1 := hF.2.1 (α * β) (Γ.mul_mem hα.1 hβ.1)
    have hg1 := hgw (α * β) (Γ'.mul_mem hα.2 hβ.2)
    have e1 : v (α * β) = v α * rcX κ α β * v β := by
      have := (hF1.2 τ₀ hτ₀).symm.trans (rc_transport hFw hα.1 β τ₀ hτ₀)
      rw [(hFw β hβ.1).2 τ₀ hτ₀] at this
      exact mul_right_cancel₀ hFτ₀ (by rw [this]; ring)
    have e2 : vg (α * β) = vg α * rcX κ α β * vg β := by
      have := (hg1.2 τ₁ hτ₁).symm.trans (rc_transport hgw hα.2 β τ₁ hτ₁)
      rw [(hgw β hβ.2).2 τ₁ hτ₁] at this
      exact mul_right_cancel₀ hgτ₁ (by rw [this]; ring)
    rw [e1, e2, hEα, hEβ]
  -- Claim 1
  have hC1 : ∀ γ ∈ Γs, ∀ g₁ ∈ Γs, (g₁ * A₀) 1 0 ≠ 0 →
      ((g₁ * A₀) 0 0 : ℝ) / ((g₁ * A₀) 1 0 : ℝ) ∈ Ioo a b →
      (γ * (g₁ * A₀)) 1 0 ≠ 0 →
      ((γ * (g₁ * A₀)) 0 0 : ℝ) / ((γ * (g₁ * A₀)) 1 0 : ℝ) ∈ Ioo a b → v γ = vg γ := by
    intro γ hγ g₁ hg₁ hA hAI hγA hγAI
    set A := g₁ * A₀
    obtain ⟨-, -, QA, -, -, -, hQA⟩ := weaklyHolomorphic_cusp_expansion hg A
    have hPA := hFtr g₁ hg₁.1
    have h1 := hPQeq A hA hAI _ _ hPA hQA
    have hF2 := rc_scale_cusp hPA (rc_transport hFw hγ.1 A)
    have hg2 := rc_scale_cusp hQA (rc_transport hgw hγ.2 A)
    have h2 := congrFun (hPQeq _ hγA hγAI _ _ hF2 hg2) ν₀
    have h1' : QA.c ν₀ = (swScale (v g₁ * rcX κ g₁ A₀) P₀).c ν₀ := by
      have := congrFun h1 ν₀; rwa [sw_prin_c _ hν₀neg, sw_prin_c _ hν₀neg] at this
    have hne : (swScale (v g₁ * rcX κ g₁ A₀) P₀).c ν₀ ≠ 0 := by
      rw [← sw_prin_c _ hν₀neg]; exact hFtr0 g₁ hg₁.1
    rw [rc_prin_scale _ _ hν₀neg, rc_prin_scale _ _ hν₀neg, h1'] at h2
    have := mul_right_cancel₀ hne h2
    exact (mul_right_cancel₀ (rcX_ne κ γ A) this).symm
  -- Claim 2
  have hσ' : ((g₀ * A₀) 1 0 : ℝ) ≠ 0 := hσ
  obtain ⟨n, hn, hπ⟩ := exists_conjT_mem hΓs (g₀ * A₀)
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hπk : ∀ k : ℤ, ((g₀ * A₀) * ModularGroup.T ^ (n : ℤ) * (g₀ * A₀)⁻¹) ^ k ∈ Γs :=
    fun k => Γs.zpow_mem hπ k
  have hEπ : ∀ k : ℤ, v (((g₀ * A₀) * ModularGroup.T ^ (n : ℤ) * (g₀ * A₀)⁻¹) ^ k) =
      vg (((g₀ * A₀) * ModularGroup.T ^ (n : ℤ) * (g₀ * A₀)⁻¹) ^ k) := by
    intro k
    have he : ((g₀ * A₀) * ModularGroup.T ^ (n : ℤ) * (g₀ * A₀)⁻¹) ^ k * (g₀ * A₀) =
        (g₀ * A₀) * ModularGroup.T ^ ((n : ℤ) * k) := by
      rw [conjT_pow]; group
    obtain ⟨m1, m0⟩ := rc_mulT (g₀ * A₀) ((n : ℤ) * k)
    refine hC1 _ (hπk k) g₀ hg₀ (hint hσ) hσI ?_ ?_
    · rw [he, m1]; exact hint hσ
    · rw [he, m1, m0]; exact hσI
  have hE : ∀ γ ∈ Γs, v γ = vg γ := by
    intro γ hγ
    obtain ⟨g₂, hg₂, hc2, hI2⟩ := sw_find hΓs A₀ hab
    obtain ⟨k, hk1, hk2⟩ := rc_iter (g₀ * A₀) (γ⁻¹ * (g₂ * A₀)) hσ' hn' hσI
    set π' := (g₀ * A₀) * ModularGroup.T ^ (n : ℤ) * (g₀ * A₀)⁻¹
    have hg₁ : π' ^ k * γ⁻¹ * g₂ ∈ Γs := Γs.mul_mem (Γs.mul_mem (hπk k) (Γs.inv_mem hγ)) hg₂
    have hA1 : π' ^ k * γ⁻¹ * g₂ * A₀ = π' ^ k * (γ⁻¹ * (g₂ * A₀)) := by group
    have hA2 : γ * (π' ^ k)⁻¹ * (π' ^ k * γ⁻¹ * g₂ * A₀) = g₂ * A₀ := by group
    have hE1 : v (γ * (π' ^ k)⁻¹) = vg (γ * (π' ^ k)⁻¹) := by
      refine hC1 _ (Γs.mul_mem hγ (Γs.inv_mem (hπk k))) _ hg₁ ?_ ?_ ?_ ?_
      · rw [hA1]; exact hint hk1
      · rw [hA1]; exact hk2
      · rw [hA2]; exact hint hc2
      · rw [hA2]; exact hI2
    have := hmul _ (Γs.mul_mem hγ (Γs.inv_mem (hπk k))) _ (hπk k) hE1 (hEπ k)
    rwa [inv_mul_cancel_right] at this
  -- Step D: `H = F - g` is a harmonic Maass form on `Γs` with multiplier `v`
  have hgd : ∀ τ ∈ uhp, DifferentiableAt ℂ g τ := fun τ hτ =>
    hg.2.1.differentiableAt (rc_uhp_open.mem_nhds hτ)
  have hFd : ∀ τ ∈ uhp, DifferentiableAt ℝ F τ := fun τ hτ =>
    (hFs.differentiableOn (by simp)).differentiableAt (rc_uhp_open.mem_nhds hτ)
  have hxiH : ∀ τ ∈ uhp, xiOperator κ (fun z ↦ F z - g z) τ = xiOperator κ F τ := by
    intro τ hτ
    unfold xiOperator
    rw [rc_wirt_sub (hFd τ hτ) ((hgd τ hτ).restrictScalars ℝ),
      LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hgd τ hτ), sub_zero]
  have hHs : ContDiffOn ℝ ∞ (fun z ↦ F z - g z) uhp :=
    hFs.sub ((hg.2.1.contDiffOn rc_uhp_open).restrict_scalars ℝ)
  have hH : (fun z ↦ F z - g z) ∈ harmonicSpace κ Γs v := by
    refine ⟨hHs, fun γ hγ => ⟨(hFw γ hγ.1).1, fun τ hτ => ?_⟩, ?_, fun A => ?_⟩
    · have h1 := (hFw γ hγ.1).2 τ hτ
      have h2 := (hgw γ hγ.2).2 τ hτ
      rw [← hE γ hγ] at h2
      unfold slashR at h1 h2 ⊢
      linear_combination h1 - h2
    · have hxF := (hyperbolicLaplacian_factor κ (hFs.of_le (by simp))).2.1 hFΔ
      exact (hyperbolicLaplacian_factor κ (hHs.of_le (by simp))).2.2
        (hxF.congr fun τ hτ => hxiH τ hτ)
    · obtain ⟨P, hP⟩ := hF.2.2.2 A
      obtain ⟨-, -, Q, -, -, -, hQ⟩ := weaklyHolomorphic_cusp_expansion hg A
      exact ⟨rcSub P Q, rc_cusp_sub hP hQ⟩
  obtain ⟨τ₂, hτ₂, hxτ₂⟩ := hxi
  obtain ⟨B, PH, hPH, ν, hν, hνneg, hcν⟩ :=
    key hΓs hH ⟨τ₂, hτ₂, by rw [hxiH τ₂ hτ₂]; exact hxτ₂⟩
  obtain ⟨PB, hPB⟩ := hF.2.2.2 B
  obtain ⟨-, -, QB, -, -, -, hQB⟩ := weaklyHolomorphic_cusp_expansion hg B
  have hdiff : PB.c ν - QB.c ν ≠ 0 := by
    have := congrFun (rc_unique hPH (rc_cusp_sub hPB hQB)) ν
    rw [rc_sub_c] at this
    rw [← this]; unfold FinExpSum.c; simpa [hν] using hcν
  obtain ⟨g₃, hg₃, hc3, hI3⟩ := sw_find hΓs B hab
  have hF3 := rc_scale_cusp hPB (rc_transport hFw hg₃.1 B)
  have hg3 := rc_scale_cusp hQB (rc_transport hgw hg₃.2 B)
  have h3 := congrFun (hPQeq _ (hint hc3) hI3 _ _ hF3 hg3) ν
  rw [rc_prin_scale _ _ hνneg, rc_prin_scale _ _ hνneg, ← hE g₃ hg₃] at h3
  apply hdiff
  have := mul_left_cancel₀ (mul_ne_zero (hvne g₃ hg₃.1) (rcX_ne κ g₃ B)) h3
  rw [this, sub_self]

/-- An exponential singularity excludes radial boundedness. -/
private lemma rc_sing_not_bdd {D : ℂ → ℂ} {r : ℝ} (hs : HasExpSingAt D r) :
    ¬ RadiallyBoundedAt D r := by
  rintro ⟨C, t₁, ht₁, hC⟩
  obtain ⟨η, t₀, hη, ht₀, hD⟩ := hs
  set t := min (min t₀ t₁) (η / (|C| + 1)) / 2 with ht
  have hpos : 0 < min (min t₀ t₁) (η / (|C| + 1)) :=
    lt_min (lt_min ht₀ ht₁) (div_pos hη (by positivity))
  have htpos : 0 < t := by positivity
  have hlt : t < min (min t₀ t₁) (η / (|C| + 1)) := by linarith
  have h1 : t < t₀ := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : t < t₁ := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : t ≤ η / (|C| + 1) := le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
  have h4 : |C| + 1 ≤ η / t := by
    rw [le_div_iff₀ htpos]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < |C| + 1)).1 h3
    linarith
  have h5 := Real.add_one_le_exp (η / t)
  have := (hD t htpos h1).trans (hC t htpos h2)
  linarith [le_abs_self C]

private theorem rc_R3 {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ} (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ v)
    (hxi : ∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) F τ ≠ 0) {h : ℂ → ℂ}
    (hFh : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - h τ) r)
    {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ}
    (hg : WeaklyHolomorphicForm lam Γ' vg g) (c' : ℝ) :
    let D : ℂ → ℂ := fun τ ↦ h τ - ee ((c' : ℂ) * τ) * g τ
    (∀ {a b : ℝ}, a < b → ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt D r) ∧
    {r : ℚ | 0 ≤ r ∧ r < 1 ∧ HasExpSingAt D r}.Infinite ∧
    ¬ ∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt D r := by
  intro D
  have hmain : ∀ {a b : ℝ}, a < b → ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt D r := by
    intro a b hab
    by_contra hno
    push Not at hno
    exact rc_main hk hΓ hF hxi hFh hg c' hab hno
  refine ⟨hmain, ?_, ?_⟩
  · have hI : ∀ n : ℕ, (1 / ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 1) := fun n =>
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    choose r hr using fun n : ℕ => hmain (hI n)
    refine Set.infinite_of_injective_forall_mem (f := r) ?_ fun n => ?_
    · intro n m hnm
      by_contra hne
      have hn := hr n; have hm := hr m
      rw [hnm] at hn
      rcases lt_or_gt_of_ne hne with h | h
      · have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by
            have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
            linarith)
        linarith [hn.1.1, hm.1.2]
      · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by
            have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
            linarith)
        linarith [hn.1.2, hm.1.1]
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hr n
      have h0 : (0 : ℝ) < r n := lt_trans (by positivity) h1
      have h1' : (r n : ℝ) < 1 := lt_of_lt_of_le h2 (by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      exact ⟨by exact_mod_cast h0.le, by exact_mod_cast h1', h3⟩
  · intro hall
    obtain ⟨r, ⟨h1, h2⟩, hs⟩ := hmain (show (0 : ℝ) < 1 by norm_num)
    exact rc_sing_not_bdd hs (hall r (by exact_mod_cast h1.le) (by exact_mod_cast h2))

/-- `g = 0` is a weakly holomorphic form (of weight `0` on `SL₂(ℤ)`). -/
private lemma rc_zero_form : WeaklyHolomorphicForm 0 ⊤ (fun _ ↦ 1) (fun _ ↦ (0 : ℂ)) := by
  refine ⟨inferInstance, differentiableOn_const _, fun γ _ => ⟨by simp, fun τ _ => by simp [slashR]⟩,
    fun A => ⟨1, 0, one_pos, fun τ _ => by simp [slashR], ?_⟩⟩
  refine Set.Finite.subset Set.finite_empty fun n hn => ?_
  exact hn.2 (by simp [qperCoeff, slashR])

private theorem rc_R1 {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ} (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ v)
    (hxi : ∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) F τ ≠ 0) {h : ℂ → ℂ}
    (hFh : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - h τ) r) :
    (∀ {a b : ℝ}, a < b → ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt h r) ∧
    {r : ℚ | 0 ≤ r ∧ r < 1 ∧ HasExpSingAt h r}.Infinite := by
  have := rc_R3 hk hΓ hF hxi hFh rc_zero_form 0
  have hD : (fun τ ↦ h τ - ee (((0 : ℝ) : ℂ) * τ) * (fun _ ↦ (0 : ℂ)) τ) = h := by
    funext τ; simp
  simp only [hD] at this
  exact ⟨this.1, this.2.1⟩

/-! ### Row 9.5.6: the core theorem (`p8:thm:gor1`) -/

/-- **Theorem 9.5.6** (`p8:thm:gor1`). Let `Γ` have finite index, `κ = k2/2 ≤ 1/2`,
`F ∈ H_κ(Γ, v)` with `ξ_κ F ≠ 0`, and `h` a function with `F - h` radially bounded at every
rational. Let `g` be a weakly holomorphic form of any real weight `λ` on any subgroup `Γ'` of
finite index with any unitary multiplier `v_g` (possibly `g = 0`), and `c' ∈ ℝ`. Then every
non-empty open interval contains a rational `r` at which `D = h - e(c'τ) g` has an exponential
singularity; in particular `D` has exponential singularities at infinitely many `r ∈ ℚ ∩ [0, 1)`
and is not radially bounded at every rational of `[0, 1)`. -/
theorem R3_core {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ} (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ v)
    (hxi : ∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) F τ ≠ 0) {h : ℂ → ℂ}
    (hFh : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - h τ) r)
    {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ}
    (hg : WeaklyHolomorphicForm lam Γ' vg g) (c' : ℝ) :
    let D : ℂ → ℂ := fun τ ↦ h τ - ee ((c' : ℂ) * τ) * g τ
    (∀ {a b : ℝ}, a < b → ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt D r) ∧
    {r : ℚ | 0 ≤ r ∧ r < 1 ∧ HasExpSingAt D r}.Infinite ∧
    ¬ ∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt D r := by
  exact rc_R3 hk hΓ hF hxi hFh hg c'

/-! ### Row 9.5.7: exponential singularities of the holomorphic part (`p8:cor:R1abstract`) -/

/-- **Corollary 9.5.7** (`p8:cor:R1abstract`). With `F` and `h` as in row 9.5.6, `h` has an
exponential singularity at a rational point of every non-empty open interval; in particular at
infinitely many `r ∈ ℚ ∩ [0, 1)` (infinitely many roots of unity `e(r)`). -/
theorem R1_abstract {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ} (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ v)
    (hxi : ∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) F τ ≠ 0) {h : ℂ → ℂ}
    (hFh : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - h τ) r) :
    (∀ {a b : ℝ}, a < b → ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt h r) ∧
    {r : ℚ | 0 ≤ r ∧ r < 1 ∧ HasExpSingAt h r}.Infinite := by
  exact rc_R1 hk hΓ hF hxi hFh

/-! ### Row 9.6.1: two cutters have the same weight (`p8:lem:weights`) -/

/-- **Lemma 9.6.1** (`p8:lem:weights`). Let `f₁, f₂` be weakly holomorphic forms of real weights
`k₁, k₂` on subgroups of finite index with unitary multipliers, `f₁` with a non-constant principal
part at some `A₀`, and `I = (a, b)` non-empty. If `f₁ - f₂` has no exponential singularity at any
rational point of `I`, then `k₁ = k₂`, and `f₁, f₂` have the same principal part at every `A` with
`A∞ ∈ ℚ ∩ I` (the singular parts given by condition (iii) agree at every exponent `ν < 0`). -/
theorem same_weight_of_same_singularities {k₁ k₂ : ℝ} {Γ₁ Γ₂ : Subgroup SL(2, ℤ)}
    {v₁ v₂ : SL(2, ℤ) → ℂ} {f₁ f₂ : ℂ → ℂ} (hf₁ : WeaklyHolomorphicForm k₁ Γ₁ v₁ f₁)
    (hf₂ : WeaklyHolomorphicForm k₂ Γ₂ v₂ f₂)
    (hprin : ∃ (A₀ : SL(2, ℤ)) (P : FinExpSum), CuspCondAt k₁ f₁ A₀ P ∧
      ∃ ν ∈ P.exps, ν < 0 ∧ P.coeff ν ≠ 0)
    {a b : ℝ} (hab : a < b)
    (hnosing : ∀ r : ℚ, (r : ℝ) ∈ Ioo a b → ¬ HasExpSingAt (fun τ ↦ f₁ τ - f₂ τ) r) :
    k₁ = k₂ ∧
      ∀ (A : SL(2, ℤ)), (A 1 0 : ℝ) ≠ 0 → (A 0 0 : ℝ) / (A 1 0 : ℝ) ∈ Ioo a b →
        ∀ P₁ P₂ : FinExpSum, CuspCondAt k₁ f₁ A P₁ → CuspCondAt k₂ f₂ A P₂ →
          ∀ ν : ℝ, ν < 0 → P₁.c ν = P₂.c ν := by
  obtain ⟨A₀, P, hcusp, ν₀, hν₀, hν₀neg, hcoeff⟩ := hprin
  -- a point of `Γ₁ A₀ ∞` in `(a, b)`
  obtain ⟨g, hg, hσ, hσI⟩ := sw_find hf₁.1 A₀ hab
  set σ := g * A₀ with hσdef
  have hσ' : σ 1 0 ≠ 0 := fun h => hσ (by rw [h]; simp)
  -- the expansion of `f₁` at `σ` (transport)
  obtain ⟨c, hc1, hcrel⟩ := slashR_transport hf₁.2.2.1 hg A₀
  have hPσ : CuspCondAt k₁ f₁ σ (swScale c P) := by
    obtain ⟨C, ε, y₀, hε, hy₀, hb⟩ := hcusp
    refine ⟨C, ε, y₀, hε, hy₀, fun τ hτ => ?_⟩
    have hτu : τ ∈ uhp := show 0 < τ.im by linarith
    rw [hcrel τ hτu, sw_scale_eval, ← mul_sub, norm_mul, hc1, one_mul]
    exact hb τ hτ
  obtain ⟨-, -, Q, -, -, -, hQσ⟩ := weaklyHolomorphic_cusp_expansion hf₂ σ
  have hPne : (swPrin (swScale c P)).c ≠ 0 := by
    intro h
    have h1 := congrFun h ν₀
    rw [sw_prin_c _ hν₀neg] at h1
    unfold FinExpSum.c swScale at h1
    simp only [if_pos hν₀] at h1
    have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc1; exact zero_ne_one hc1
    exact hcoeff ((mul_eq_zero.1 h1).resolve_left hc0)
  have hrat : ∀ A : SL(2, ℤ), (A 1 0 : ℝ) ≠ 0 →
      ((((A 0 0 : ℚ) / (A 1 0 : ℚ) : ℚ) : ℝ) = (A 0 0 : ℝ) / (A 1 0 : ℝ)) := fun A _ => by
    push_cast; rfl
  have hk : k₂ = k₁ := by
    refine (sw_compare hσ' hPσ hQσ (Or.inl hPne) ?_).1
    have := hnosing ((σ 0 0 : ℚ) / (σ 1 0 : ℚ)) (by rw [hrat σ hσ]; exact hσI)
    rwa [hrat σ hσ] at this
  refine ⟨hk.symm, fun A hA hAI P₁ P₂ h₁ h₂ ν hν => ?_⟩
  have hA' : A 1 0 ≠ 0 := fun h => hA (by rw [h]; simp)
  by_cases hz : (swPrin P₁).c ≠ 0 ∨ (swPrin P₂).c ≠ 0
  · have hns : ¬ HasExpSingAt (fun τ ↦ f₁ τ - f₂ τ) ((A 0 0 : ℝ) / (A 1 0 : ℝ)) := by
      have := hnosing ((A 0 0 : ℚ) / (A 1 0 : ℚ)) (by rw [hrat A hA]; exact hAI)
      rwa [hrat A hA] at this
    have := (sw_compare hA' h₁ h₂ hz hns).2
    have h1 := congrFun this ν
    rw [sw_prin_c _ hν, sw_prin_c _ hν] at h1
    exact h1.symm
  · push_neg at hz
    have h1 := congrFun hz.1 ν
    have h2 := congrFun hz.2 ν
    rw [sw_prin_c _ hν] at h1 h2
    simp only [Pi.zero_apply] at h1 h2
    rw [h1, h2]

/-! ### Proof of row 9.7.1 (`p8:thm:gor2`) -/

private lemma g2_line_im (r t : ℝ) : ((r : ℂ) + (t : ℂ) * I).im = t := by simp

private lemma g2_ee_line (x r t : ℝ) :
    ‖ee ((x : ℂ) * ((r : ℂ) + (t : ℂ) * I))‖ = Real.exp (-2 * π * x * t) := by
  rw [norm_ee_mul, g2_line_im]

private lemma g2_rb_ee (c : ℂ) (x : ℝ) (r : ℝ) :
    RadiallyBoundedAt (fun τ ↦ c * ee ((x : ℂ) * τ)) r := by
  refine ⟨‖c‖ * Real.exp (2 * π * |x|), 1, one_pos, fun t ht ht1 => ?_⟩
  rw [norm_mul, g2_ee_line]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h1 : -x * t ≤ |x| := by
    have : |x * t| ≤ |x| := by
      rw [abs_mul, abs_of_pos ht]; exact mul_le_of_le_one_right (abs_nonneg _) ht1.le
    linarith [neg_abs_le (x * t)]
  nlinarith [Real.pi_pos]

private lemma g2_rb_sub {f g : ℂ → ℂ} {r : ℝ} (hf : RadiallyBoundedAt f r)
    (hg : RadiallyBoundedAt g r) : RadiallyBoundedAt (fun τ ↦ f τ - g τ) r := by
  obtain ⟨C₁, t₁, ht₁, h₁⟩ := hf
  obtain ⟨C₂, t₂, ht₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (h₁ t ht (lt_of_lt_of_le htt (min_le_left _ _)))
    (h₂ t ht (lt_of_lt_of_le htt (min_le_right _ _))))

/-- An exponential singularity survives the addition of a radially bounded function. -/
private lemma g2_sing_add {D β : ℂ → ℂ} {r : ℝ} (hD : HasExpSingAt D r)
    (hβ : RadiallyBoundedAt β r) : HasExpSingAt (fun τ ↦ D τ + β τ) r := by
  obtain ⟨η, t₀, hη, ht₀, hs⟩ := hD
  obtain ⟨C, t₁, ht₁, hC⟩ := hβ
  set t₂ := min (min t₀ t₁) (η / (2 * (|C| + 1))) with ht₂
  have ht₂pos : 0 < t₂ := lt_min (lt_min ht₀ ht₁) (div_pos hη (by positivity))
  refine ⟨η / 2, t₂, by positivity, ht₂pos, fun t ht htt => ?_⟩
  have h0 : t < t₀ := lt_of_lt_of_le htt ((min_le_left _ _).trans (min_le_left _ _))
  have h1 : t < t₁ := lt_of_lt_of_le htt ((min_le_left _ _).trans (min_le_right _ _))
  have h2 : t ≤ η / (2 * (|C| + 1)) := (lt_of_lt_of_le htt (min_le_right _ _)).le
  have hx : |C| + 1 ≤ η / 2 / t := by
    rw [le_div_iff₀ ht]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C| + 1))).1 h2
    linarith
  have hD' := hs t ht h0
  have hβ' := hC t ht h1
  have he : Real.exp (η / t) = Real.exp (η / 2 / t) * Real.exp (η / 2 / t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (η / 2 / t)
  have h4 : 1 ≤ Real.exp (η / 2 / t) := Real.one_le_exp (by positivity)
  have h5 : Real.exp (η / 2 / t) + |C| ≤ Real.exp (η / t) := by
    rw [he]; nlinarith
  calc Real.exp (η / 2 / t) ≤ Real.exp (η / t) - |C| := by linarith
    _ ≤ ‖D ((r : ℂ) + (t : ℂ) * I)‖ - ‖β ((r : ℂ) + (t : ℂ) * I)‖ := by
        linarith [le_abs_self C]
    _ ≤ ‖D ((r : ℂ) + (t : ℂ) * I) + β ((r : ℂ) + (t : ℂ) * I)‖ := by
        have := norm_sub_le (D ((r : ℂ) + (t : ℂ) * I) + β ((r : ℂ) + (t : ℂ) * I))
          (β ((r : ℂ) + (t : ℂ) * I))
        rw [add_sub_cancel_right] at this
        linarith

/-- An exponential singularity survives multiplication by a function bounded below. -/
private lemma g2_sing_mul {D u : ℂ → ℂ} {r m t₁ : ℝ} (hD : HasExpSingAt D r) (hm : 0 < m)
    (ht₁ : 0 < t₁) (hu : ∀ t : ℝ, 0 < t → t < t₁ → m ≤ ‖u ((r : ℂ) + (t : ℂ) * I)‖) :
    HasExpSingAt (fun τ ↦ u τ * D τ) r := by
  obtain ⟨η, t₀, hη, ht₀, hs⟩ := hD
  set t₂ := min (min t₀ t₁) (η / (2 * (|Real.log m| + 1))) with ht₂
  have ht₂pos : 0 < t₂ := lt_min (lt_min ht₀ ht₁) (div_pos hη (by positivity))
  refine ⟨η / 2, t₂, by positivity, ht₂pos, fun t ht htt => ?_⟩
  have h0 : t < t₀ := lt_of_lt_of_le htt ((min_le_left _ _).trans (min_le_left _ _))
  have h1 : t < t₁ := lt_of_lt_of_le htt ((min_le_left _ _).trans (min_le_right _ _))
  have h2 : t ≤ η / (2 * (|Real.log m| + 1)) := (lt_of_lt_of_le htt (min_le_right _ _)).le
  have hx : |Real.log m| + 1 ≤ η / 2 / t := by
    rw [le_div_iff₀ ht]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|Real.log m| + 1))).1 h2
    linarith
  rw [norm_mul]
  calc Real.exp (η / 2 / t) ≤ Real.exp (Real.log m + η / t) := by
        refine Real.exp_le_exp.2 ?_
        have : η / t = η / 2 / t + η / 2 / t := by ring
        rw [this]; linarith [neg_abs_le (Real.log m)]
    _ = m * Real.exp (η / t) := by rw [Real.exp_add, Real.exp_log hm]
    _ ≤ ‖u ((r : ℂ) + (t : ℂ) * I)‖ * ‖D ((r : ℂ) + (t : ℂ) * I)‖ :=
        mul_le_mul (hu t ht h1) (hs t ht h0) (by positivity) (norm_nonneg _)

private lemma g2_ee_zero (τ : ℂ) : ee (((0 : ℝ) : ℂ) * τ) = 1 := by simp [ee]

private lemma g2_ee_mul (x y : ℝ) (τ : ℂ) :
    ee ((x : ℂ) * τ) * ee ((y : ℂ) * τ) = ee (((x + y : ℝ) : ℂ) * τ) := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem g2_main {M : ℂ → ℂ} (γ : ℝ)
    (cM : ℂ) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hP1 : F ∈ harmonicSpace (1 / 2) Γ v)
    (hP2 : ∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0)
    (hP3 : ∀ r : ℚ,
      RadiallyBoundedAt (fun τ ↦ F τ - ee ((γ : ℂ) * τ) * (M (ee τ) - cM)) r)
    {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ}
    (hg : WeaklyHolomorphicForm lam Γ' vg g) (c : ℝ) {a b : ℝ} (hab : a < b) :
    (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ ee ((γ : ℂ) * τ) * (M (ee τ) - cM) - g τ) r) ∧
    (∃ r' : ℚ, (r' : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ M (ee τ) - ee ((c : ℂ) * τ) * g τ) r') ∧
    (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ ee ((γ : ℂ) * τ) * M (ee τ) - g τ) r) ∧
    (∃ r' : ℚ, (r' : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ (M (ee τ) - cM) - ee ((c : ℂ) * τ) * g τ) r') := by
  have e2 : ((1 : ℤ) : ℝ) / 2 = 1 / 2 := by norm_num
  have hP1' : F ∈ harmonicSpace (((1 : ℤ) : ℝ) / 2) Γ v := by rw [e2]; exact hP1
  have hP2' : ∃ τ ∈ uhp, xiOperator (((1 : ℤ) : ℝ) / 2) F τ ≠ 0 := by rw [e2]; exact hP2
  have hk : (1 : ℤ) ≤ 1 := le_rfl
  have hFh2 : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - ee ((γ : ℂ) * τ) * M (ee τ)) r := by
    intro r
    have := g2_rb_sub (hP3 r) (g2_rb_ee cM γ r)
    convert this using 2 with τ
    ring
  -- (a) and (c)
  have hA : ∀ {hh : ℂ → ℂ}, (∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - hh τ) r) →
      ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt (fun τ ↦ hh τ - g τ) r := by
    intro hh hFh
    obtain ⟨r, hr, hs⟩ := (rc_R3 hk hΓ hP1' hP2' hFh hg 0).1 hab
    refine ⟨r, hr, ?_⟩
    simpa only [g2_ee_zero, one_mul] using hs
  -- (b)
  have hB : ∃ r' : ℚ, (r' : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ M (ee τ) - ee ((c : ℂ) * τ) * g τ) r' := by
    obtain ⟨r, hr, hs⟩ := (rc_R3 hk hΓ hP1' hP2' hFh2 hg (γ + c)).1 hab
    refine ⟨r, hr, ?_⟩
    have hm := g2_sing_mul (u := fun τ ↦ ee (((-γ : ℝ) : ℂ) * τ)) hs
      (Real.exp_pos (-(2 * π * |γ|))) one_pos fun t ht ht1 => by
        rw [g2_ee_line]
        refine Real.exp_le_exp.2 ?_
        have : |γ * t| ≤ |γ| := by
          rw [abs_mul, abs_of_pos ht]; exact mul_le_of_le_one_right (abs_nonneg _) ht1.le
        nlinarith [Real.pi_pos, neg_abs_le (γ * t)]
    convert hm using 2 with τ
    rw [mul_sub, ← mul_assoc, ← mul_assoc, g2_ee_mul, g2_ee_mul]
    rw [show (-γ + γ : ℝ) = 0 by ring, show (-γ + (γ + c) : ℝ) = c by ring, g2_ee_zero, one_mul]
  refine ⟨hA hP3, hB, hA hFh2, ?_⟩
  obtain ⟨r, hr, hs⟩ := hB
  refine ⟨r, hr, ?_⟩
  have := g2_sing_add hs (β := fun _ ↦ -cM) ⟨‖cM‖, 1, one_pos, fun t _ _ => by simp⟩
  convert this using 2 with τ
  ring

/-! ### Row 9.7.1: Ramanujan's (R3), in every reading (`p8:thm:gor2`) -/

/-- **Theorem 9.7.1** (`p8:thm:gor2`). Let `M` be holomorphic on `|q| < 1`, `γ ∈ ℝ`, `c_M ∈ ℂ`,
`h_M(τ) = e(γτ)(M(e(τ)) - c_M)`. Suppose there are `Γ` of finite index, a unitary multiplier `v`
and `F` with (P1) `F ∈ H_{1/2}(Γ, v)`, (P2) `ξ_{1/2} F ≠ 0`, (P3) `F - h_M` radially bounded at
every rational. Let `g` be a weakly holomorphic form of any real weight on any subgroup of finite
index with any unitary multiplier, and `c ∈ ℝ`. Then in every non-empty open interval there are
rationals `r`, `r'` with (a) `h_M - g` exponentially singular at `r` and (b)
`M(e(τ)) - e(cτ) g(τ)` exponentially singular at `r'`; both remain true for `c_M = 0` in `h_M`
and for `M - c_M` in place of `M` in (b). -/
theorem R3_all_seventeen {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M (Metric.ball 0 1)) (γ : ℝ)
    (cM : ℂ) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hP1 : F ∈ harmonicSpace (1 / 2) Γ v)
    (hP2 : ∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0)
    (hP3 : ∀ r : ℚ,
      RadiallyBoundedAt (fun τ ↦ F τ - ee ((γ : ℂ) * τ) * (M (ee τ) - cM)) r)
    {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ}
    (hg : WeaklyHolomorphicForm lam Γ' vg g) (c : ℝ) {a b : ℝ} (hab : a < b) :
    (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ ee ((γ : ℂ) * τ) * (M (ee τ) - cM) - g τ) r) ∧
    (∃ r' : ℚ, (r' : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ M (ee τ) - ee ((c : ℂ) * τ) * g τ) r') ∧
    (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ ee ((γ : ℂ) * τ) * M (ee τ) - g τ) r) ∧
    (∃ r' : ℚ, (r' : ℝ) ∈ Ioo a b ∧
      HasExpSingAt (fun τ ↦ (M (ee τ) - cM) - ee ((c : ℂ) * τ) * g τ) r') := by
  exact g2_main γ cM hΓ hP1 hP2 hP3 hg c hab

end MockTheta.HarmonicMaass
