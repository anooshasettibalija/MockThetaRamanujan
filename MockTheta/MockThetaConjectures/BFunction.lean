import MockTheta.MockThetaConjectures.AFunction
import MockTheta.BaileyChain.FifthPairs
import MockTheta.FifthOrder.Bailey
import MockTheta.FifthOrder.Hecke

/-!
# The function `B(z)` and its Laurent coefficients

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.5 The function `B(z)` and a Hecke-type identity for `f₀, f₁`.

Proves Andrews' Hecke-type identities for `f₀, f₁` in sign-function form (`p9:prop:hecke-sg`),
defines Hickerson's function `B(z, q)` (`p9:def:B`), and proves its functional equations and
residue (`p9:lem:B-fe`) and its Laurent coefficients (`p9:thm:B-coeff`).

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.hecke_sg` — the Hecke-type identities in sign-function form.
* `MockTheta.MockThetaConjectures.Hickerson.B` — the function `B(z, q)`.
* `MockTheta.MockThetaConjectures.Hickerson.B_functional_equations` — functional equations and residue.
* `MockTheta.MockThetaConjectures.Hickerson.B_laurent_coefficients` — the Laurent coefficients.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.5.1`, `10.5.2`,
`10.5.3`, `10.5.4`.

Hickerson's Theorem 3.2 (`B_expansion`, row `10.5.5`) is in
`MockTheta.MockThetaConjectures.BExpansion`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (f0 f1)

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Proposition 10.5.1 — Hecke-type identities for `f₀, f₁` in `sg`-form (`p9:prop:hecke-sg`) -/

private lemma two_dvd_mul_five_add_one_z (n : ℤ) : (2 : ℤ) ∣ n * (5 * n + 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (5 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (5 * k + 3), by ring⟩

private lemma two_dvd_mul_five_add_three_z (n : ℤ) : (2 : ℤ) ∣ n * (5 * n + 3) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (5 * (k + k) + 3), by ring⟩
  · exact ⟨(2 * k + 1) * (5 * k + 4), by ring⟩

private lemma cast_ediv_two_z {a : ℤ} (h : (2 : ℤ) ∣ a) : ((a / 2 : ℤ) : ℝ) = (a : ℝ) / 2 := by
  rcases h with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left k (by norm_num)]
  push_cast
  ring

private lemma cone_summable_hecke {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {β : ℝ} (E : ℤ × ℤ → ℤ)
    (hE : ∀ p : ℤ × ℤ, (E p : ℝ) = (5 / 2 : ℝ) * (p.1 : ℝ) ^ 2 + β * (p.1 : ℝ) - (p.2 : ℝ) ^ 2) :
    Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ (-1 : ℂ) ^ p.1.2 * q ^ E p.1) := by
  refine Summable.of_norm ?_
  have hc := MockTheta.FifthOrder.Fifth.cone_summable (α := (5 / 2 : ℝ)) (β := β) (γ := 1) (δ := 0)
    (by norm_num) (by norm_num) hq0 hq1
  refine hc.congr fun p ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
    ← Real.rpow_intCast ‖q‖ (E p.1), hE p.1]
  simp only [one_mul, zero_mul, sub_zero]

private lemma cone_summable_sub_hecke {P : ℤ × ℤ → Prop}
    (hP : ∀ p : ℤ × ℤ, P p → |p.2| ≤ |p.1|)
    {g : ℤ × ℤ → ℂ} (hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1)) :
    Summable (fun p : {p : ℤ × ℤ // P p} ↦ g p.1) := by
  let incl : {p : ℤ × ℤ // P p} → {p : ℤ × ℤ // |p.2| ≤ |p.1|} := fun p ↦ ⟨p.1, hP p.1 p.2⟩
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ x.1) h)
  exact hg.comp_injective hinj

private lemma tsum_Icc_sub_eq_sg_sum {g : ℤ × ℤ → ℂ}
    (hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1)) :
    Summable (fun p : ℤ × ℤ ↦
      ‖if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * g ((p.1 + p.2) / 2, (p.1 - p.2) / 2) else 0‖) ∧
    (∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g (n, j) - g (-(n : ℤ) - 1, j))) =
      ∑' p : ℤ × ℤ,
        if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * g ((p.1 + p.2) / 2, (p.1 - p.2) / 2) else 0 := by
  -- Bijection between `{p : ℤ × ℤ // |p.2| ≤ |p.1|}` split into `n ≥ |j|` and `n < -|j|`
  -- and `{(r, s) : ℤ × ℤ // sg r = sg s ∧ r ≡ s (mod 2)}` via `(n, j) ↦ (n + j, n - j)`.
  let Pplus : ℤ × ℤ → Prop := fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2
  let Pminus : ℤ × ℤ → Prop := fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0
  have hPplus_cone : ∀ p : ℤ × ℤ, Pplus p → |p.2| ≤ |p.1| := fun ⟨n, j⟩ ⟨h1, h2⟩ ↦ by
    dsimp only [Pplus] at h1 h2 ⊢
    rw [abs_le]; constructor <;> cases abs_cases n <;> omega
  have hPminus_cone : ∀ p : ℤ × ℤ, Pminus p → |p.2| ≤ |p.1| := fun ⟨n, j⟩ ⟨h1, h2⟩ ↦ by
    dsimp only [Pminus] at h1 h2 ⊢
    rw [abs_le]; constructor <;> cases abs_cases n <;> omega
  have hg_plus : Summable (fun p : {p : ℤ × ℤ // Pplus p} ↦ g p.1) :=
    cone_summable_sub_hecke hPplus_cone hg
  have hg_minus : Summable (fun p : {p : ℤ × ℤ // Pminus p} ↦ g p.1) :=
    cone_summable_sub_hecke hPminus_cone hg
  -- Step 1: Collapse `∑' n : ℕ, ∑ j ∈ Icc (-n) n, (g (n, j) - g (-n - 1, j))` to cone difference
  let ePlus : (Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ)) ≃ {p : ℤ × ℤ // Pplus p} :=
    { toFun := fun s ↦ ⟨((s.1 : ℤ), s.2.1), by
        have h := Finset.mem_Icc.mp s.2.2; exact ⟨by omega, by omega⟩⟩
      invFun := fun p ↦ ⟨p.1.1.toNat, ⟨p.1.2, by
        rw [Finset.mem_Icc]
        have h1 := p.2.1; have h2 := p.2.2
        have hn : (p.1.1.toNat : ℤ) = p.1.1 := Int.toNat_of_nonneg (by omega)
        omega⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by simp only [Int.toNat_natCast]
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        dsimp only [Pplus] at h1 h2
        apply Subtype.ext
        exact Prod.ext (Int.toNat_of_nonneg (by dsimp only; omega)) rfl }
  let eMinus : (Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ)) ≃ {p : ℤ × ℤ // Pminus p} :=
    { toFun := fun s ↦ ⟨(-(s.1 : ℤ) - 1, s.2.1), by
        have h := Finset.mem_Icc.mp s.2.2; exact ⟨by omega, by omega⟩⟩
      invFun := fun p ↦ ⟨(-p.1.1 - 1).toNat, ⟨p.1.2, by
        rw [Finset.mem_Icc]
        have h1 := p.2.1; have h2 := p.2.2
        have hn : ((-p.1.1 - 1).toNat : ℤ) = -p.1.1 - 1 := Int.toNat_of_nonneg (by omega)
        omega⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
        have h1 : (-(-(n : ℤ) - 1) - 1).toNat = n := by omega
        refine Sigma.ext h1 ?_
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr rfl
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        dsimp only [Pminus] at h1 h2
        apply Subtype.ext
        have hn : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
        exact Prod.ext (by dsimp only; omega) rfl }
  have hsPlus_sig : Summable (fun s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ g ((s.1 : ℤ), s.2.1)) :=
    ePlus.summable_iff.mpr hg_plus
  have hsMinus_sig : Summable (fun s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ g (-(s.1 : ℤ) - 1, s.2.1)) :=
    eMinus.summable_iff.mpr hg_minus
  have hsum_plus : (∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (n, j)) =
      ∑' p : {p : ℤ × ℤ // Pplus p}, g p.1 := by
    rw [← ePlus.tsum_eq]
    have hsig := hsPlus_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)
    change _ = ∑' s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ), g ((s.1 : ℤ), s.2.1)
    rw [hsig]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, ← Finset.sum_attach (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (n, j))]
    rfl
  have hsum_minus : (∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(n : ℤ) - 1, j)) =
      ∑' p : {p : ℤ × ℤ // Pminus p}, g p.1 := by
    rw [← eMinus.tsum_eq]
    have hsig := hsMinus_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)
    change _ = ∑' s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(s.1 : ℤ) - 1, s.2.1)
    rw [hsig]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, ← Finset.sum_attach (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (-(n : ℤ) - 1, j))]
    rfl
  have hs_n_plus : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (n, j)) := by
    have h := hsPlus_sig.sigma' (fun _ ↦ (hasSum_fintype _).summable)
    refine h.congr fun n ↦ ?_
    rw [tsum_fintype]
    exact Finset.sum_attach (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (n, j))
  have hs_n_minus : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(n : ℤ) - 1, j)) := by
    have h := hsMinus_sig.sigma' (fun _ ↦ (hasSum_fintype _).summable)
    refine h.congr fun n ↦ ?_
    rw [tsum_fintype]
    exact Finset.sum_attach (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (-(n : ℤ) - 1, j))
  have hcone_diff :
      (∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g (n, j) - g (-(n : ℤ) - 1, j))) =
        (∑' p : {p : ℤ × ℤ // Pplus p}, g p.1) - (∑' p : {p : ℤ × ℤ // Pminus p}, g p.1) := by
    rw [← hsum_plus, ← hsum_minus, ← hs_n_plus.tsum_sub hs_n_minus]
    exact tsum_congr fun n ↦ Finset.sum_sub_distrib _ _
  -- Step 2: Reindex `Pplus` and `Pminus` to `(r, s) = (n + j, n - j)`
  let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + p.2, p.1 - p.2)
  have hφ_inj : Function.Injective φ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  let termP : ℤ × ℤ → ℂ := fun p ↦
    if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 % 2 = p.2 % 2 then g ((p.1 + p.2) / 2, (p.1 - p.2) / 2) else 0
  let termM : ℤ × ℤ → ℂ := fun p ↦
    if p.1 < 0 ∧ p.2 < 0 ∧ p.1 % 2 = p.2 % 2 then g ((p.1 + p.2) / 2, (p.1 - p.2) / 2) else 0
  let eP_rs : {p : ℤ × ℤ // Pplus p} → ℤ × ℤ := fun p ↦ φ p.1
  have heP_inj : Function.Injective eP_rs := fun a b h ↦ Subtype.ext (hφ_inj h)
  have htermP_supp : ∀ q : ℤ × ℤ, q ∉ Set.range eP_rs → termP q = 0 := fun ⟨r, s⟩ hq ↦ by
    dsimp only [termP]
    split_ifs with h
    · exfalso
      apply hq
      refine ⟨⟨((r + s) / 2, (r - s) / 2), ⟨by omega, by omega⟩⟩, ?_⟩
      simp only [eP_rs, φ, Prod.mk.injEq]
      omega
    · rfl
  let eM_rs : {p : ℤ × ℤ // Pminus p} → ℤ × ℤ := fun p ↦ φ p.1
  have heM_inj : Function.Injective eM_rs := fun a b h ↦ Subtype.ext (hφ_inj h)
  have htermM_supp : ∀ q : ℤ × ℤ, q ∉ Set.range eM_rs → termM q = 0 := fun ⟨r, s⟩ hq ↦ by
    dsimp only [termM]
    split_ifs with h
    · exfalso
      apply hq
      refine ⟨⟨((r + s) / 2, (r - s) / 2), ⟨by omega, by omega⟩⟩, ?_⟩
      simp only [eM_rs, φ, Prod.mk.injEq]
      omega
    · rfl
  have htermP_comp : ∀ p : {p : ℤ × ℤ // Pplus p}, termP (eP_rs p) = g p.1 := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
    dsimp only [Pplus] at h1 h2
    dsimp only [termP, eP_rs, φ]
    have hcond : 0 ≤ n + j ∧ 0 ≤ n - j ∧ (n + j) % 2 = (n - j) % 2 := ⟨h1, h2, by omega⟩
    rw [if_pos hcond]
    have h1' : (n + j + (n - j)) / 2 = n := by omega
    have h2' : (n + j - (n - j)) / 2 = j := by omega
    rw [h1', h2']
  have htermM_comp : ∀ p : {p : ℤ × ℤ // Pminus p}, termM (eM_rs p) = g p.1 := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
    dsimp only [Pminus] at h1 h2
    dsimp only [termM, eM_rs, φ]
    have hcond : n + j < 0 ∧ n - j < 0 ∧ (n + j) % 2 = (n - j) % 2 := ⟨h1, h2, by omega⟩
    rw [if_pos hcond]
    have h1' : (n + j + (n - j)) / 2 = n := by omega
    have h2' : (n + j - (n - j)) / 2 = j := by omega
    rw [h1', h2']
  have hs_termP_norm : Summable (fun p : ℤ × ℤ ↦ ‖termP p‖) := by
    rw [← heP_inj.summable_iff (fun q hq ↦ by rw [htermP_supp q hq, norm_zero])]
    exact (hg_plus.norm).congr fun p ↦ by simp only [Function.comp_def, htermP_comp]
  have hs_termM_norm : Summable (fun p : ℤ × ℤ ↦ ‖termM p‖) := by
    rw [← heM_inj.summable_iff (fun q hq ↦ by rw [htermM_supp q hq, norm_zero])]
    exact (hg_minus.norm).congr fun p ↦ by simp only [Function.comp_def, htermM_comp]
  have hpoint : ∀ p : ℤ × ℤ,
      termP p - termM p =
        if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * g ((p.1 + p.2) / 2, (p.1 - p.2) / 2) else 0 := fun ⟨r, s⟩ ↦ by
    dsimp only [termP, termM]
    by_cases hpar : r % 2 = s % 2
    · by_cases hr : 0 ≤ r <;> by_cases hs : 0 ≤ s
      · have hsg : sg r = sg s := by rw [sg_of_nonneg hr, sg_of_nonneg hs]
        simp [hr, hs, hpar, hsg, sg_of_nonneg hs, not_lt.mpr hr]
      · have hsg : sg r ≠ sg s := by rw [sg_of_nonneg hr, sg_of_neg (not_le.mp hs)]; norm_num
        simp [hr, hs, hpar, hsg, not_lt.mpr hr]
      · have hsg : sg r ≠ sg s := by rw [sg_of_neg (not_le.mp hr), sg_of_nonneg hs]; norm_num
        simp [hr, hs, hpar, hsg, not_lt.mpr hs]
      · have hr' : r < 0 := not_le.mp hr
        have hs' : s < 0 := not_le.mp hs
        have hsg : sg r = sg s := by rw [sg_of_neg hr', sg_of_neg hs']
        simp [hr, hs, hr', hs', hpar, hsg, sg_of_neg hs']
    · simp [hpar]
  refine ⟨?_, ?_⟩
  · refine (hs_termP_norm.add hs_termM_norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [← hpoint p]
    exact norm_sub_le _ _
  · have htP : (∑' p : {p : ℤ × ℤ // Pplus p}, g p.1) = ∑' p : ℤ × ℤ, termP p := by
      have hsub : Function.support termP ⊆ Set.range eP_rs := fun q hq ↦
        by_contra fun hnot ↦ hq (htermP_supp q hnot)
      rw [← heP_inj.tsum_eq hsub]
      exact tsum_congr fun p ↦ (htermP_comp p).symm
    have htM : (∑' p : {p : ℤ × ℤ // Pminus p}, g p.1) = ∑' p : ℤ × ℤ, termM p := by
      have hsub : Function.support termM ⊆ Set.range eM_rs := fun q hq ↦
        by_contra fun hnot ↦ hq (htermM_supp q hnot)
      rw [← heM_inj.tsum_eq hsub]
      exact tsum_congr fun p ↦ (htermM_comp p).symm
    rw [hcone_diff, htP, htM, ← (Summable.of_norm hs_termP_norm).tsum_sub (Summable.of_norm hs_termM_norm)]
    exact tsum_congr hpoint

private lemma differentiableAt_cPoly (n : ℕ) (q : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ MockTheta.BaileyChain.Fifth.cPoly w n) q := by
  unfold MockTheta.BaileyChain.Fifth.cPoly
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (differentiableAt_id.pow _).const_mul _

private lemma differentiableOn_cPoly (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ MockTheta.BaileyChain.Fifth.cPoly q n) {q : ℂ | ‖q‖ < 1} :=
  fun q _ ↦ (differentiableAt_cPoly n q).differentiableWithinAt

private lemma norm_cPoly_le {q : ℂ} (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖MockTheta.BaileyChain.Fifth.cPoly q n‖ ≤ 2 * (n : ℝ) + 1 := by
  unfold MockTheta.BaileyChain.Fifth.cPoly
  calc ‖∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat)‖
      ≤ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ‖(-1 : ℂ) ^ j * q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq
    _ = ((Finset.Icc (-(n : ℤ)) (n : ℤ)).card : ℝ) := by simp
    _ = 2 * (n : ℝ) + 1 := by
        rw [Int.card_Icc]
        have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
        rw [h]; push_cast; ring

private lemma qPochhammer_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer (-q) q n ≠ 0 := by
  unfold qPochhammer
  rw [Finset.prod_ne_zero_iff]
  intro k _ h0
  have h1 : ‖(-q) * q ^ k‖ = 1 := by
    rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, norm_neg, norm_pow, ← pow_succ'] at h1
  have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  linarith

private lemma differentiableAt_qPochhammer_neg (n : ℕ) (q : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ qPochhammer (-w) w n) q := by
  induction n with
  | zero =>
    simp only [qPochhammer_zero]
    exact differentiableAt_const 1
  | succ n ih =>
    have hfun : (fun w : ℂ ↦ qPochhammer (-w) w (n + 1)) =
        fun w : ℂ ↦ qPochhammer (-w) w n * (1 - -w * w ^ n) :=
      funext fun w ↦ qPochhammer_succ_right (-w) w n
    rw [hfun]
    exact ih.mul ((differentiableAt_const 1).sub ((differentiableAt_id.neg).mul (differentiableAt_id.pow n)))

private lemma differentiableOn_inv_qPochhammer_neg (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ 1 / qPochhammer (-q) q n) {q : ℂ | ‖q‖ < 1} := fun q hq ↦
  ((differentiableAt_const 1).div (differentiableAt_qPochhammer_neg n q)
    (qPochhammer_neg_ne_zero hq n)).differentiableWithinAt

private lemma qPochhammer_zero_zero (n : ℕ) : qPochhammer (0 : ℂ) 0 n = 1 := by
  unfold qPochhammer
  exact Finset.prod_eq_one fun k _ ↦ by simp

private lemma f0_alpha_series {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 1 q * f0 q = ∑' n : ℕ, q ^ (n ^ 2) * MockTheta.BaileyChain.Fifth.alpha_f0 q n := by
  have hlim := MockTheta.FifthOrder.Bailey.limiting_lemma (s := 1) (Or.inl rfl) 0
    (α := fun n w ↦ MockTheta.BaileyChain.Fifth.alpha_f0 w n)
    (β := fun n w ↦ 1 / qPochhammer (-w) w n)
    (fun n ↦ by
      cases n with
      | zero => exact differentiableOn_cPoly 0
      | succ n =>
        exact ((differentiableOn_pow _).mul (differentiableOn_cPoly (n + 1))).sub
          ((differentiableOn_pow _).mul (differentiableOn_cPoly n)))
    differentiableOn_inv_qPochhammer_neg
    (fun w hw ↦ by
      change BaileyPairBase (w ^ 0) (w ^ 1) (MockTheta.BaileyChain.Fifth.alpha_f0 w)
        (fun n ↦ 1 / qPochhammer (-w) w n)
      rw [pow_zero, pow_one]
      by_cases hw0 : w = 0
      · subst hw0
        intro n
        simp only [neg_zero, one_mul, qPochhammer_zero_zero, div_one]
        rw [Finset.sum_eq_single 0]
        · simp [MockTheta.BaileyChain.Fifth.alpha_f0, MockTheta.BaileyChain.Fifth.cPoly]
        · intro r _ hr0
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          simp only [MockTheta.BaileyChain.Fifth.alpha_f0]
          have h1 : (m + 2).choose 2 ≠ 0 := by
            rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
            have : 2 ≤ (m + 2) * (m + 1) := by nlinarith
            omega
          have h2 : ((m + 1) ^ 2 + 3 * (m + 1) - 2) / 2 ≠ 0 := by
            have : (m + 1) ^ 2 + 3 * (m + 1) = m ^ 2 + 5 * m + 4 := by ring
            omega
          rw [zero_pow h1, zero_pow h2]; ring
        · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos n))).elim
      · exact (MockTheta.BaileyChain.Fifth.four_pairs hw0 hw).2.2.2.2.1)
    (fun ρ hρ ↦ ⟨4, 1, fun n w hw ↦ by
      have hw1 : ‖w‖ ≤ 1 := le_trans hw hρ.le
      cases n with
      | zero =>
        simp only [MockTheta.BaileyChain.Fifth.alpha_f0, Nat.cast_zero, add_zero, pow_one]
        have h0 := norm_cPoly_le hw1 0
        simp only [Nat.cast_zero, mul_zero, zero_add] at h0
        linarith
      | succ n =>
        simp only [MockTheta.BaileyChain.Fifth.alpha_f0, pow_one]
        have h1 : ‖w ^ ((n + 2).choose 2) * MockTheta.BaileyChain.Fifth.cPoly w (n + 1)‖ ≤
            2 * ((n + 1 : ℕ) : ℝ) + 1 := by
          rw [norm_mul, norm_pow]
          calc ‖w‖ ^ ((n + 2).choose 2) * ‖MockTheta.BaileyChain.Fifth.cPoly w (n + 1)‖
              ≤ 1 * (2 * ((n + 1 : ℕ) : ℝ) + 1) :=
                mul_le_mul (pow_le_one₀ (norm_nonneg w) hw1) (norm_cPoly_le hw1 (n + 1))
                  (norm_nonneg _) zero_le_one
            _ = 2 * ((n + 1 : ℕ) : ℝ) + 1 := one_mul _
        have h2 : ‖w ^ (((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2) * MockTheta.BaileyChain.Fifth.cPoly w n‖ ≤
            2 * (n : ℝ) + 1 := by
          rw [norm_mul, norm_pow]
          calc ‖w‖ ^ (((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2) * ‖MockTheta.BaileyChain.Fifth.cPoly w n‖
              ≤ 1 * (2 * (n : ℝ) + 1) :=
                mul_le_mul (pow_le_one₀ (norm_nonneg w) hw1) (norm_cPoly_le hw1 n)
                  (norm_nonneg _) zero_le_one
            _ = 2 * (n : ℝ) + 1 := one_mul _
        calc ‖w ^ ((n + 2).choose 2) * MockTheta.BaileyChain.Fifth.cPoly w (n + 1) -
                w ^ (((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2) * MockTheta.BaileyChain.Fifth.cPoly w n‖
            ≤ _ := norm_sub_le _ _
          _ ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) + (2 * (n : ℝ) + 1) := add_le_add h1 h2
          _ ≤ 4 * (1 + ((n + 1 : ℕ) : ℝ)) := by push_cast; linarith⟩)
    hq1
  have hEq := hlim.2.2
  simp only [pow_zero, one_pow, one_mul, pow_one, mul_one_div] at hEq
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ1_eq : Jprod 1 q = qPochhammerInf q q := by simp [Jprod]
  rw [← hJ1_eq] at hEq
  have hf0_eq : f0 q = ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer (-q) q n := rfl
  rw [hf0_eq, hEq, ← mul_assoc, mul_one_div_cancel hJ1_ne, one_mul]

private lemma f1_alpha_diff (n : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ MockTheta.BaileyChain.Fifth.alpha_f1 w n) {q : ℂ | ‖q‖ < 1} := by
  intro w hw
  have h1q : 1 - w ≠ 0 := fun h0 ↦ by
    have : ‖w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith [show ‖w‖ < 1 from hw]
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ ((n + 1).choose 2)) w :=
    differentiableAt_id.pow _
  have h2a : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u ^ (2 * n + 1)) w :=
    (differentiableAt_const 1).fun_sub (differentiableAt_id.pow _)
  have h2b : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u) w :=
    (differentiableAt_const 1).fun_sub differentiableAt_id
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - u ^ (2 * n + 1)) / (1 - u)) w :=
    h2a.fun_div h2b h1q
  have h3 : DifferentiableAt ℂ (fun u : ℂ ↦ MockTheta.BaileyChain.Fifth.cPoly u n) w :=
    differentiableAt_cPoly n w
  unfold MockTheta.BaileyChain.Fifth.alpha_f1
  exact ((h1.fun_mul h2).fun_mul h3).differentiableWithinAt

private lemma f1_bailey_pair (w : ℂ) (hw : ‖w‖ < 1) :
    MockTheta.FifthOrder.Bailey.IsPair 1 (w ^ 1) w
      (fun n ↦ MockTheta.BaileyChain.Fifth.alpha_f1 w n) (fun n ↦ 1 / qPochhammer (-w) w n) := by
  change BaileyPairBase (w ^ 1) (w ^ 1) (MockTheta.BaileyChain.Fifth.alpha_f1 w)
    (fun n ↦ 1 / qPochhammer (-w) w n)
  rw [pow_one]
  by_cases hw0 : w = 0
  · subst hw0
    intro n
    simp only [neg_zero, zero_mul, qPochhammer_zero_zero, div_one]
    rw [Finset.sum_eq_single 0]
    · simp [MockTheta.BaileyChain.Fifth.alpha_f1, MockTheta.BaileyChain.Fifth.cPoly]
    · intro r _ hr0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      simp only [MockTheta.BaileyChain.Fifth.alpha_f1]
      have h1 : (m + 2).choose 2 ≠ 0 := by
        rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
        have : 2 ≤ (m + 2) * (m + 1) := by nlinarith
        omega
      rw [zero_pow h1]; ring
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos n))).elim
  · exact (MockTheta.BaileyChain.Fifth.four_pairs hw0 hw).2.2.2.2.2.1

private lemma f1_alpha_growth (ρ : ℝ) (hρ : ρ < 1) :
    ∃ (K : ℝ) (k : ℕ), ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ ρ →
      ‖MockTheta.BaileyChain.Fifth.alpha_f1 w n‖ ≤ K * (1 + (n : ℝ)) ^ k := by
  refine ⟨4, 2, fun n w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw hρ
  have h1w : 1 - w ≠ 0 := fun h0 ↦ by
    have : ‖w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have hgeom : (1 - w ^ (2 * n + 1)) / (1 - w) = ∑ k ∈ Finset.range (2 * n + 1), w ^ k := by
    rw [div_eq_iff h1w]
    exact (geom_sum_mul_neg w (2 * n + 1)).symm
  have hgeom_le : ‖(1 - w ^ (2 * n + 1)) / (1 - w)‖ ≤ 2 * (n : ℝ) + 1 := by
    rw [hgeom]
    calc ‖∑ k ∈ Finset.range (2 * n + 1), w ^ k‖
        ≤ ∑ k ∈ Finset.range (2 * n + 1), ‖w ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw1.le
      _ = 2 * (n : ℝ) + 1 := by simp
  dsimp only [MockTheta.BaileyChain.Fifth.alpha_f1]
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖w‖ ^ ((n + 1).choose 2) * ‖(1 - w ^ (2 * n + 1)) / (1 - w)‖ *
          ‖MockTheta.BaileyChain.Fifth.cPoly w n‖
      ≤ 1 * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) :=
        mul_le_mul (mul_le_mul (pow_le_one₀ (norm_nonneg w) hw1.le) hgeom_le
          (norm_nonneg _) zero_le_one) (norm_cPoly_le hw1.le n) (norm_nonneg _) (by positivity)
    _ ≤ 4 * (1 + (n : ℝ)) ^ 2 := by nlinarith

private lemma f1_alpha_series {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 1 q * f1 q =
      ∑' n : ℕ, q ^ (n ^ 2 + n) * q ^ ((n + 1).choose 2) * (1 - q ^ (2 * n + 1)) *
        MockTheta.BaileyChain.Fifth.cPoly q n := by
  have h1q0 : 1 - q ≠ 0 := fun h0 ↦ by
    have : ‖q‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have hlim := MockTheta.FifthOrder.Bailey.limiting_lemma (s := 1) (Or.inl rfl) 1
    (α := fun n w ↦ MockTheta.BaileyChain.Fifth.alpha_f1 w n)
    (β := fun n w ↦ 1 / qPochhammer (-w) w n)
    f1_alpha_diff differentiableOn_inv_qPochhammer_neg f1_bailey_pair f1_alpha_growth hq1
  have hEq := hlim.2.2
  simp only [pow_one, one_mul, mul_one_div] at hEq
  have hJ1_split : Jprod 1 q = (1 - q) * qPochhammerInf (q * q) q := by
    simp only [Jprod, pow_one]
    exact qPochhammerInf_shift q hq1
  have hq2_ne : qPochhammerInf (q * q) q ≠ 0 := by
    have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
    intro h0; rw [h0, mul_zero] at hJ1_split; exact hJ1_ne hJ1_split
  have hf1_eq : f1 q = ∑' n : ℕ, q ^ n * q ^ (n ^ 2) / qPochhammer (-q) q n := by
    unfold f1
    exact tsum_congr fun n ↦ by rw [pow_add, mul_comm (q ^ n)]
  rw [hf1_eq, hEq, hJ1_split]
  have hcancel : ∀ S : ℂ,
      (1 - q) * qPochhammerInf (q * q) q * (1 / qPochhammerInf (q * q) q * S) = (1 - q) * S :=
    fun S ↦ by
      calc (1 - q) * qPochhammerInf (q * q) q * (1 / qPochhammerInf (q * q) q * S)
          = (1 - q) * (qPochhammerInf (q * q) q * (1 / qPochhammerInf (q * q) q)) * S := by ring
        _ = (1 - q) * S := by rw [mul_one_div_cancel hq2_ne, mul_one]
  rw [hcancel, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [MockTheta.BaileyChain.Fifth.alpha_f1]
  have halg : ∀ A B C D : ℂ,
      (1 - q) * (A * (B * (C / (1 - q)) * D)) = A * B * C * D := fun A B C D ↦ by
    field_simp [h1q0]
  rw [show q ^ n * q ^ (n ^ 2) = q ^ (n ^ 2 + n) by rw [pow_add]; ring]
  exact halg (q ^ (n ^ 2 + n)) (q ^ ((n + 1).choose 2)) (1 - q ^ (2 * n + 1))
    (MockTheta.BaileyChain.Fifth.cPoly q n)

private lemma choose_two_succ_mul_two (n : ℕ) :
    (((n + 1).choose 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have hd : 2 ∣ (n + 1) * n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k + 1) * k, by ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  have hnat : (n + 1) * n / 2 * 2 = (n + 1) * n := Nat.div_mul_cancel hd
  have hZ : (((n + 1) * n / 2 : ℕ) : ℤ) * 2 = (((n + 1) * n : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℤ)) hnat
  rw [hZ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- **Proposition 10.5.1** (`p9:prop:hecke-sg`, Hickerson Thm. 3.0).
Andrews' Hecke-type identities for `f₀(q)` and `f₁(q)` in sign-function form: for `0 < ‖q‖ < 1`,
`J₁ f₀(q) = ∑_{sg(r) = sg(s), r ≡ s (mod 2)} sg(r) (-1)^{(r-s)/2} q^{rs + (3(r+s)² + 2(r+s))/8}`,
`J₁ f₁(q) = ∑_{sg(r) = sg(s), r ≡ s (mod 2)} sg(r) (-1)^{(r-s)/2} q^{rs + (3(r+s)² + 6(r+s))/8}`. -/
theorem hecke_sg {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Summable (fun p : ℤ × ℤ ↦
      ‖if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
            q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 2 * (p.1 + p.2)) / 8) else 0‖) ∧
    Jprod 1 q * f0 q = (∑' p : ℤ × ℤ,
      if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
          q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 2 * (p.1 + p.2)) / 8) else 0) ∧
    Summable (fun p : ℤ × ℤ ↦
      ‖if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
            q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 6 * (p.1 + p.2)) / 8) else 0‖) ∧
    Jprod 1 q * f1 q = (∑' p : ℤ × ℤ,
      if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
          q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 6 * (p.1 + p.2)) / 8) else 0) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  -- Step 1: `f₀`
  let g0 : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 1) / 2 - p.2 ^ 2)
  have hg0 : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g0 p.1) := by
    refine cone_summable_hecke hq0 hq1 (β := 1 / 2)
      (fun p ↦ p.1 * (5 * p.1 + 1) / 2 - p.2 ^ 2) fun p ↦ ?_
    rw [Int.cast_sub, cast_ediv_two_z (two_dvd_mul_five_add_one_z p.1)]
    push_cast; ring
  have hsg0 := tsum_Icc_sub_eq_sg_sum hg0
  have hg0_rs : ∀ p : ℤ × ℤ, p.1 % 2 = p.2 % 2 →
      g0 ((p.1 + p.2) / 2, (p.1 - p.2) / 2) =
        (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
          q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 2 * (p.1 + p.2)) / 8) := fun ⟨r, s⟩ hpar ↦ by
    dsimp only [g0]
    congr 2
    obtain ⟨n, hn⟩ : ∃ n : ℤ, r + s = 2 * n := ⟨(r + s) / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, r - s = 2 * j := ⟨(r - s) / 2, by omega⟩
    have hr : r = n + j := by omega
    have hs : s = n - j := by omega
    rw [hn, hj, Int.mul_ediv_cancel_left n (by norm_num), Int.mul_ediv_cancel_left j (by norm_num),
      hr, hs]
    have h8 : 3 * (2 * n) ^ 2 + 2 * (2 * n) = 8 * (n * (5 * n + 1) / 2 - n ^ 2) := by
      have hd := Int.mul_ediv_cancel' (two_dvd_mul_five_add_one_z n)
      linarith
    rw [h8, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  have hf0_cone : Jprod 1 q * f0 q =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g0 (n, j) - g0 (-(n : ℤ) - 1, j)) := by
    rw [f0_alpha_series hq0 hq1]
    -- Split `∑_{n ≥ 0} q^{n²} α_n = ∑_{n ≥ 0} A_n - ∑_{n ≥ 0} B_n`
    let A0 : ℕ → ℂ := fun n ↦
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g0 (n, j)
    let B0 : ℕ → ℂ := fun n ↦
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g0 (-(n : ℤ) - 1, j)
    have hA0_eq : ∀ n : ℕ, q ^ (n ^ 2) * q ^ ((n + 1).choose 2) * MockTheta.BaileyChain.Fifth.cPoly q n =
        A0 n := fun n ↦ by
      simp only [A0, MockTheta.BaileyChain.Fifth.cPoly, Finset.mul_sum, g0]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsq_nn : 0 ≤ (n : ℤ) ^ 2 - j ^ 2 := by nlinarith
      rw [← mul_assoc, mul_comm (q ^ (n ^ 2) * q ^ ((n + 1).choose 2)) ((-1 : ℂ) ^ j), mul_assoc,
        mul_assoc, ← zpow_natCast q (n ^ 2), ← zpow_natCast q ((n + 1).choose 2),
        ← zpow_natCast q (((n : ℤ) ^ 2 - j ^ 2).toNat), Int.toNat_of_nonneg hsq_nn,
        ← zpow_add₀ hqne, ← zpow_add₀ hqne]
      congr 2
      have hch := choose_two_succ_mul_two n
      have h2 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_one_z (n : ℤ))
      push_cast; linarith
    have hB0_eq : ∀ n : ℕ,
        q ^ ((n + 1) ^ 2) * q ^ (((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2) *
          MockTheta.BaileyChain.Fifth.cPoly q n = B0 n := fun n ↦ by
      simp only [B0, MockTheta.BaileyChain.Fifth.cPoly, Finset.mul_sum, g0]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsq_nn : 0 ≤ (n : ℤ) ^ 2 - j ^ 2 := by nlinarith
      rw [← mul_assoc, mul_comm (q ^ ((n + 1) ^ 2) * _) ((-1 : ℂ) ^ j), mul_assoc, mul_assoc,
        ← zpow_natCast q ((n + 1) ^ 2),
        ← zpow_natCast q (((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2),
        ← zpow_natCast q (((n : ℤ) ^ 2 - j ^ 2).toNat), Int.toNat_of_nonneg hsq_nn,
        ← zpow_add₀ hqne, ← zpow_add₀ hqne]
      congr 2
      have hdiv_nat : 2 ∣ (n + 1) ^ 2 + 3 * (n + 1) - 2 := by
        have hrew : (n + 1) ^ 2 + 3 * (n + 1) - 2 = n * (n + 5) + 2 := by
          have : (n + 1) ^ 2 + 3 * (n + 1) = n * (n + 5) + 4 := by ring
          omega
        rw [hrew]
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 5) + 1, by ring⟩
        · exact ⟨(2 * k + 1) * (k + 3) + 1, by ring⟩
      have h1 : ((((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2 : ℕ) : ℤ) * 2 =
          ((n : ℤ) + 1) ^ 2 + 3 * ((n : ℤ) + 1) - 2 := by
        have hnat : ((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2 * 2 = (n + 1) ^ 2 + 3 * (n + 1) - 2 :=
          Nat.div_mul_cancel hdiv_nat
        have hge : 2 ≤ (n + 1) ^ 2 + 3 * (n + 1) := by nlinarith
        have hZ : ((((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2 : ℕ) : ℤ) * 2 =
            (((n + 1) ^ 2 + 3 * (n + 1) - 2 : ℕ) : ℤ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℤ)) hnat
        rw [hZ, Nat.cast_sub hge, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat]
      have h2 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_one_z (-(n : ℤ) - 1))
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      linarith
    have hsA0 : Summable A0 := by
      have hPplus_cone : ∀ p : ℤ × ℤ, (0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2) → |p.2| ≤ |p.1| :=
        fun ⟨n, j⟩ ⟨h1, h2⟩ ↦ by dsimp only at h1 h2 ⊢; rw [abs_le]; constructor <;> cases abs_cases n <;> omega
      let ePlus : (Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ)) ≃
          {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2} :=
        { toFun := fun s ↦ ⟨((s.1 : ℤ), s.2.1), by
            have h := Finset.mem_Icc.mp s.2.2; exact ⟨by omega, by omega⟩⟩
          invFun := fun p ↦ ⟨p.1.1.toNat, ⟨p.1.2, by
            rw [Finset.mem_Icc]
            have h1 := p.2.1; have h2 := p.2.2
            have hn : (p.1.1.toNat : ℤ) = p.1.1 := Int.toNat_of_nonneg (by omega)
            omega⟩⟩
          left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by simp only [Int.toNat_natCast]
          right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
            dsimp only at h1 h2
            apply Subtype.ext; exact Prod.ext (Int.toNat_of_nonneg (by dsimp only; omega)) rfl }
      have h := (ePlus.summable_iff.mpr (cone_summable_sub_hecke hPplus_cone hg0)).sigma'
        (fun _ ↦ (hasSum_fintype _).summable)
      refine h.congr fun n ↦ ?_
      rw [tsum_fintype]
      exact Finset.sum_attach (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g0 (n, j))
    have hsB0 : Summable B0 := by
      have hPminus_cone : ∀ p : ℤ × ℤ, (p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) → |p.2| ≤ |p.1| :=
        fun ⟨n, j⟩ ⟨h1, h2⟩ ↦ by dsimp only at h1 h2 ⊢; rw [abs_le]; constructor <;> cases abs_cases n <;> omega
      let eMinus : (Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ)) ≃
          {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} :=
        { toFun := fun s ↦ ⟨(-(s.1 : ℤ) - 1, s.2.1), by
            have h := Finset.mem_Icc.mp s.2.2; exact ⟨by omega, by omega⟩⟩
          invFun := fun p ↦ ⟨(-p.1.1 - 1).toNat, ⟨p.1.2, by
            rw [Finset.mem_Icc]
            have h1 := p.2.1; have h2 := p.2.2
            have hn : ((-p.1.1 - 1).toNat : ℤ) = -p.1.1 - 1 := Int.toNat_of_nonneg (by omega)
            omega⟩⟩
          left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
            have h1 : (-(-(n : ℤ) - 1) - 1).toNat = n := by omega
            refine Sigma.ext h1 ?_
            exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr rfl
          right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
            dsimp only at h1 h2
            apply Subtype.ext
            have hn : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
            exact Prod.ext (by dsimp only; omega) rfl }
      have h := (eMinus.summable_iff.mpr (cone_summable_sub_hecke hPminus_cone hg0)).sigma'
        (fun _ ↦ (hasSum_fintype _).summable)
      refine h.congr fun n ↦ ?_
      rw [tsum_fintype]
      exact Finset.sum_attach (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g0 (-(n : ℤ) - 1, j))
    have hsplit : (∑' n : ℕ, q ^ (n ^ 2) * MockTheta.BaileyChain.Fifth.alpha_f0 q n) =
        (∑' n : ℕ, A0 n) - (∑' n : ℕ, B0 n) := by
      have hs_alpha : Summable (fun n : ℕ ↦ q ^ (n ^ 2) * MockTheta.BaileyChain.Fifth.alpha_f0 q n) := by
        rw [← summable_nat_add_iff 1]
        have hsA1 : Summable (fun n : ℕ ↦ A0 (n + 1)) := (summable_nat_add_iff 1).mpr hsA0
        refine (hsA1.sub hsB0).congr fun n ↦ ?_
        simp only [MockTheta.BaileyChain.Fifth.alpha_f0, mul_sub, ← mul_assoc, hA0_eq (n + 1), hB0_eq n]
      rw [hs_alpha.tsum_eq_zero_add, hsA0.tsum_eq_zero_add]
      have h0_eq : q ^ (0 ^ 2) * MockTheta.BaileyChain.Fifth.alpha_f0 q 0 = A0 0 := by
        have h := hA0_eq 0
        have hc : (0 + 1).choose 2 = 0 := by decide
        rw [hc, pow_zero, mul_one] at h
        exact h
      have htail : (∑' n : ℕ, q ^ ((n + 1) ^ 2) * MockTheta.BaileyChain.Fifth.alpha_f0 q (n + 1)) =
          (∑' n : ℕ, A0 (n + 1)) - (∑' n : ℕ, B0 n) := by
        rw [← ((summable_nat_add_iff 1).mpr hsA0).tsum_sub hsB0]
        refine tsum_congr fun n ↦ ?_
        simp only [MockTheta.BaileyChain.Fifth.alpha_f0, mul_sub, ← mul_assoc, hA0_eq (n + 1), hB0_eq n]
      rw [h0_eq, htail]; ring
    rw [hsplit, ← hsA0.tsum_sub hsB0]
    exact tsum_congr fun n ↦ (Finset.sum_sub_distrib _ _).symm
  -- Step 2: `f₁`
  let g1 : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 3) / 2 - p.2 ^ 2)
  have hg1 : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g1 p.1) := by
    refine cone_summable_hecke hq0 hq1 (β := 3 / 2)
      (fun p ↦ p.1 * (5 * p.1 + 3) / 2 - p.2 ^ 2) fun p ↦ ?_
    rw [Int.cast_sub, cast_ediv_two_z (two_dvd_mul_five_add_three_z p.1)]
    push_cast; ring
  have hsg1 := tsum_Icc_sub_eq_sg_sum hg1
  have hg1_rs : ∀ p : ℤ × ℤ, p.1 % 2 = p.2 % 2 →
      g1 ((p.1 + p.2) / 2, (p.1 - p.2) / 2) =
        (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
          q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 6 * (p.1 + p.2)) / 8) := fun ⟨r, s⟩ hpar ↦ by
    dsimp only [g1]
    congr 2
    obtain ⟨n, hn⟩ : ∃ n : ℤ, r + s = 2 * n := ⟨(r + s) / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, r - s = 2 * j := ⟨(r - s) / 2, by omega⟩
    have hr : r = n + j := by omega
    have hs : s = n - j := by omega
    rw [hn, hj, Int.mul_ediv_cancel_left n (by norm_num), Int.mul_ediv_cancel_left j (by norm_num),
      hr, hs]
    have h8 : 3 * (2 * n) ^ 2 + 6 * (2 * n) = 8 * (n * (5 * n + 3) / 2 - n ^ 2) := by
      have hd := Int.mul_ediv_cancel' (two_dvd_mul_five_add_three_z n)
      linarith
    rw [h8, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  have hf1_cone : Jprod 1 q * f1 q =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g1 (n, j) - g1 (-(n : ℤ) - 1, j)) := by
    rw [f1_alpha_series hq0 hq1]
    refine tsum_congr fun n ↦ ?_
    simp only [MockTheta.BaileyChain.Fifth.cPoly, Finset.mul_sum, g1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hsq_nn : 0 ≤ (n : ℤ) ^ 2 - j ^ 2 := by nlinarith
    have hch := choose_two_succ_mul_two n
    have hexp1 : ((n ^ 2 + n : ℕ) : ℤ) + ((n + 1).choose 2 : ℕ) + ((n : ℤ) ^ 2 - j ^ 2) =
        (n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2 := by
      have h2 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_three_z (n : ℤ))
      push_cast; linarith
    have hexp2 : (n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2 + ((2 * n + 1 : ℕ) : ℤ) =
        (-(n : ℤ) - 1) * (5 * (-(n : ℤ) - 1) + 3) / 2 - j ^ 2 := by
      have h1 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_three_z (n : ℤ))
      have h2 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_three_z (-(n : ℤ) - 1))
      push_cast; linarith
    have hp1 : q ^ (n ^ 2 + n) * q ^ ((n + 1).choose 2) * q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat) =
        q ^ ((n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2) := by
      rw [← zpow_natCast q (n ^ 2 + n), ← zpow_natCast q ((n + 1).choose 2),
        ← zpow_natCast q (((n : ℤ) ^ 2 - j ^ 2).toNat), Int.toNat_of_nonneg hsq_nn,
        ← zpow_add₀ hqne, ← zpow_add₀ hqne, hexp1]
    have hp2 : q ^ ((n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2) * q ^ (2 * n + 1) =
        q ^ ((-(n : ℤ) - 1) * (5 * (-(n : ℤ) - 1) + 3) / 2 - j ^ 2) := by
      rw [← zpow_natCast q (2 * n + 1), ← zpow_add₀ hqne, hexp2]
    calc q ^ (n ^ 2 + n) * q ^ ((n + 1).choose 2) * (1 - q ^ (2 * n + 1)) *
            ((-1 : ℂ) ^ j * q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat))
        = (-1 : ℂ) ^ j * (q ^ (n ^ 2 + n) * q ^ ((n + 1).choose 2) *
            q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat)) * (1 - q ^ (2 * n + 1)) := by ring
      _ = (-1 : ℂ) ^ j * q ^ ((n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2) * (1 - q ^ (2 * n + 1)) := by
          rw [hp1]
      _ = (-1 : ℂ) ^ j * q ^ ((n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2) -
            (-1 : ℂ) ^ j * (q ^ ((n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2) * q ^ (2 * n + 1)) := by
          ring
      _ = (-1 : ℂ) ^ j * q ^ ((n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j ^ 2) -
            (-1 : ℂ) ^ j * q ^ ((-(n : ℤ) - 1) * (5 * (-(n : ℤ) - 1) + 3) / 2 - j ^ 2) := by
          rw [hp2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hsg0.1.congr fun p ↦ ?_
    by_cases h : sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2
    · simp only [h, and_self, ↓reduceIte, hg0_rs p h.2, mul_assoc]
    · simp only [h, ↓reduceIte]
  · rw [hf0_cone, hsg0.2]
    refine tsum_congr fun p ↦ ?_
    by_cases h : sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2
    · simp only [h, and_self, ↓reduceIte, hg0_rs p h.2, mul_assoc]
    · simp only [h, ↓reduceIte]
  · refine hsg1.1.congr fun p ↦ ?_
    by_cases h : sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2
    · simp only [h, and_self, ↓reduceIte, hg1_rs p h.2, mul_assoc]
    · simp only [h, ↓reduceIte]
  · rw [hf1_cone, hsg1.2]
    refine tsum_congr fun p ↦ ?_
    by_cases h : sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2
    · simp only [h, and_self, ↓reduceIte, hg1_rs p h.2, mul_assoc]
    · simp only [h, ↓reduceIte]

/-! ### Definition 10.5.2 — Hickerson's theta function `B(z, q)` (`p9:def:B`) -/

/-- **Definition 10.5.2** (`p9:def:B`, Hickerson Def. 3.0).
For `0 < ‖q‖ < 1` and `z ∈ ℂˣ \ q^(2ℤ)`,
`B(z, q) := z² J₂ j(-z, q) j(z, q³) / j(z, q²)`. -/
noncomputable def B (z q : ℂ) : ℂ :=
  z ^ 2 * Jprod 2 q * j (-z) q * j z (q ^ 3) / j z (q ^ 2)

/-! ### Lemma 10.5.3 — Functional equations and residue of `B` (`p9:lem:B-fe`) -/

/-- **Lemma 10.5.3** (`p9:lem:B-fe`, Hickerson (3.5), (3.14)).
For `0 < ‖q‖ < 1`:
(a) For all `z ≠ 0`, `B (q⁶ z) q = -z⁻⁵ B z q` and `B z⁻¹ q = z⁻⁵ B z q`.
(b) `B` has residue `2 q⁵` at `z = q²`, and is analytic at `ω q²` for every `ω` with `ω⁵ = 1`,
`ω ≠ 1`. -/
theorem B_functional_equations {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ z : ℂ, z ≠ 0 → B (q ^ 6 * z) q = -z ^ (-5 : ℤ) * B z q ∧
      B z⁻¹ q = z ^ (-5 : ℤ) * B z q) ∧
    Tendsto (fun z : ℂ ↦ (z - q ^ 2) * B z q) (𝓝[≠] (q ^ 2)) (nhds (2 * q ^ 5)) ∧
    (∀ ω : ℂ, ω ^ 5 = 1 → ω ≠ 1 → AnalyticAt ℂ (fun z : ℂ ↦ B z q) (ω * q ^ 2)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq2ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hqne
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ2_ne : Jprod 2 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 2 (by omega)
  refine ⟨fun z hz ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · -- `B (q^6 * z) q = -z^(-5) * B z q`
    have h1 : j (-(q ^ 6 * z)) q = (q ^ 15)⁻¹ * (z ^ 6)⁻¹ * j (-z) q := by
      rw [show -(q ^ 6 * z) = q ^ (6 : ℤ) * (-z) by rw [zpow_ofNat]; ring,
        j_shift_zpow hq0 hq1 (neg_ne_zero.mpr hz) 6]
      rw [show (6 : ℤ) * ((6 : ℤ) - 1) / 2 = 15 by norm_num,
        show (-1 : ℂ) ^ (6 : ℤ) = 1 by norm_num, one_mul,
        zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat,
        show (-z) ^ 6 = z ^ 6 by ring]
    have h2 : j (q ^ 6 * z) (q ^ 3) = (q ^ 3)⁻¹ * (z ^ 2)⁻¹ * j z (q ^ 3) := by
      rw [show q ^ 6 * z = (q ^ 3) ^ (2 : ℤ) * z by rw [zpow_ofNat]; ring,
        j_shift_zpow hq30 hq31 hz 2]
      rw [show (2 : ℤ) * ((2 : ℤ) - 1) / 2 = 1 by norm_num,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_mul,
        zpow_neg_one, zpow_neg, zpow_ofNat]
    have h3 : j (q ^ 6 * z) (q ^ 2) = -(q ^ 6)⁻¹ * (z ^ 3)⁻¹ * j z (q ^ 2) := by
      rw [show q ^ 6 * z = (q ^ 2) ^ (3 : ℤ) * z by rw [zpow_ofNat]; ring,
        j_shift_zpow hq20 hq21 hz 3]
      rw [show (3 : ℤ) * ((3 : ℤ) - 1) / 2 = 3 by norm_num,
        show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num,
        zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, show (q ^ 2) ^ 3 = q ^ 6 by ring]
      ring
    simp only [B, h1, h2, h3]
    have halg : ∀ (J2 jmz jz3 jz2 : ℂ),
        (q ^ 6 * z) ^ 2 * J2 * ((q ^ 15)⁻¹ * (z ^ 6)⁻¹ * jmz) *
            ((q ^ 3)⁻¹ * (z ^ 2)⁻¹ * jz3) / (-(q ^ 6)⁻¹ * (z ^ 3)⁻¹ * jz2) =
          -z ^ (-5 : ℤ) * (z ^ 2 * J2 * jmz * jz3 / jz2) := fun J2 jmz jz3 jz2 ↦ by
      by_cases hden : jz2 = 0
      · simp [hden]
      · rw [zpow_neg, zpow_ofNat]
        field_simp [hqne, hz, hden]
    exact halg _ _ _ _
  · -- `B z⁻¹ q = z^(-5) * B z q`
    have h1 : j (-z⁻¹) q = z⁻¹ * j (-z) q := by
      rw [show -z⁻¹ = (-z)⁻¹ by ring, j_inv hq0 hq1 (neg_ne_zero.mpr hz)]
      field_simp [hz]
    have h2 : j z⁻¹ (q ^ 3) = -z⁻¹ * j z (q ^ 3) := j_inv hq30 hq31 hz
    have h3 : j z⁻¹ (q ^ 2) = -z⁻¹ * j z (q ^ 2) := j_inv hq20 hq21 hz
    simp only [B, h1, h2, h3]
    have halg : ∀ (J2 jmz jz3 jz2 : ℂ),
        (z⁻¹) ^ 2 * J2 * (z⁻¹ * jmz) * (-z⁻¹ * jz3) / (-z⁻¹ * jz2) =
          z ^ (-5 : ℤ) * (z ^ 2 * J2 * jmz * jz3 / jz2) := fun J2 jmz jz3 jz2 ↦ by
      by_cases hden : jz2 = 0
      · simp [hden]
      · rw [zpow_neg, zpow_ofNat]
        field_simp [hz, hden]
    exact halg _ _ _ _
  · -- Residue at `z = q²` is `2 q⁵`
    have hres_j := (residue_inv_j hq0 hq1 0 (b := 1) (m := 2) le_rfl (by omega)).2
      (z₀ := q ^ 2) (k := 1) hq2ne (by simp)
    simp only [zpow_zero, one_mul, pow_one, show (1 : ℤ) + 1 = 2 by rfl,
      show ((1 : ℤ) - 1) / 2 = 0 by norm_num, mul_zero,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, Nat.cast_one] at hres_j
    have hnum_c : ContinuousAt (fun w : ℂ ↦ w ^ 2 * Jprod 2 q * j (-w) q * j w (q ^ 3)) (q ^ 2) := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 * Jprod 2 q) (q ^ 2) :=
        (differentiableAt_id.pow 2).fun_mul (differentiableAt_const _)
      have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ j (-w) q) (q ^ 2) := by
        have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).differentiableAt
          (isOpen_compl_singleton.mem_nhds hq2ne)
        simpa only [pow_one, neg_one_mul] using h
      have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ j w (q ^ 3)) (q ^ 2) :=
        (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds hq2ne)
      exact ((h1.fun_mul h2).fun_mul h3).continuousAt
    have hjmq2 : j (-(q ^ 2)) q = q⁻¹ * (2 * Jprod 2 q ^ 2 / Jprod 1 q) := by
      have h1 : j (q * (-q)) q = -(-q)⁻¹ * j (-q) q := j_mul_q hq0 hq1 (neg_ne_zero.mpr hqne)
      rw [show -(q ^ 2) = q * (-q) by ring, h1]
      have h2 : j (-q) q = j (-1) q := by
        have hs := j_symm hq0 (neg_ne_zero.mpr one_ne_zero)
        rw [div_neg, div_one] at hs; exact hs
      rw [h2, j_neg_one hq0 hq1, inv_neg, neg_neg]
    have hjq23 : j (q ^ 2) (q ^ 3) = Jprod 1 q := by
      have hs := j_symm hq30 hqne
      rw [show q ^ 3 / q = q ^ 2 by field_simp [hqne]] at hs
      rw [hs]
      have h := (J_rules hq0 hq1 1 le_rfl).1
      simpa only [J, mul_one, Nat.cast_one, zpow_one] using h.symm
    have hval : ((q ^ 2) ^ 2 * Jprod 2 q * j (-(q ^ 2)) q * j (q ^ 2) (q ^ 3)) *
        (q ^ 2 / Jprod 2 q ^ 3) = 2 * q ^ 5 := by
      rw [hjmq2, hjq23]
      field_simp [hqne, hJ1_ne, hJ2_ne]
    have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j
    rw [hval] at hprod
    refine hprod.congr fun w ↦ by simp only [B]; ring
  · -- Analyticity at `ω q²` for `ω⁵ = 1`, `ω ≠ 1`
    intro ω hω5 hωne
    have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num)] at hω5; exact zero_ne_one hω5
    have hω_norm : ‖ω‖ = 1 := by
      have h5 : ‖ω‖ ^ 5 = 1 := by rw [← norm_pow, hω5, norm_one]
      nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1), sq_nonneg (‖ω‖ ^ 2 - 1)]
    have hz0 : ω * q ^ 2 ≠ 0 := mul_ne_zero hω0 hq2ne
    have hj_ne : j (ω * q ^ 2) (q ^ 2) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := ((j_zeros hq20 hq21).2.1 hz0).mp h0
      have hnorm : ‖q ^ 2‖ = ‖q ^ 2‖ ^ k := by
        have := congrArg norm hk
        simpa only [norm_mul, hω_norm, one_mul, norm_zpow] using this
      have hk1 : k = 1 := by
        rcases lt_trichotomy k 1 with hlt | rfl | hgt
        · have hge : ‖q ^ 2‖ ^ (1 : ℤ) < ‖q ^ 2‖ ^ k :=
            (zpow_lt_zpow_iff_right_of_lt_one₀ hq20 hq21).mpr hlt
          rw [zpow_one] at hge; linarith
        · rfl
        · have hle : ‖q ^ 2‖ ^ k < ‖q ^ 2‖ ^ (1 : ℤ) :=
            (zpow_lt_zpow_iff_right_of_lt_one₀ hq20 hq21).mpr hgt
          rw [zpow_one] at hle; linarith
      rw [hk1, zpow_one] at hk
      exact hωne (mul_right_cancel₀ hq2ne (hk.trans (one_mul _).symm))
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2 * Jprod 2 q) (ω * q ^ 2) :=
      ((analyticAt_id.pow 2).mul analyticAt_const)
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ j (-w) q) (ω * q ^ 2) := by
      have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).analyticAt
        (isOpen_compl_singleton.mem_nhds hz0)
      simpa only [pow_one, neg_one_mul] using h
    have h3 : AnalyticAt ℂ (fun w : ℂ ↦ j w (q ^ 3)) (ω * q ^ 2) :=
      (j_zeros hq30 hq31).1.analyticAt (isOpen_compl_singleton.mem_nhds hz0)
    have h4 : AnalyticAt ℂ (fun w : ℂ ↦ j w (q ^ 2)) (ω * q ^ 2) :=
      (j_zeros hq20 hq21).1.analyticAt (isOpen_compl_singleton.mem_nhds hz0)
    unfold B
    exact ((h1.mul h2).mul h3).div h4 hj_ne

/-! ### Theorem 10.5.4 — Laurent coefficients of `B` (`p9:thm:B-coeff`, Hickerson Thm. 3.1) -/

private lemma sg_neg_one_sub (a : ℤ) : sg (-1 - a) = -sg a := by
  by_cases ha : 0 ≤ a
  · rw [sg_of_nonneg ha, sg_of_neg (by omega)]
  · rw [sg_of_neg (not_le.mp ha), sg_of_nonneg (by omega), neg_neg]

private lemma neg_one_zpow_neg (j : ℤ) : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
  rw [zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]

private lemma B_qexp_one (n j : ℤ) :
    (n + j) * (n - j) + (3 : ℤ) * ((-1 - n) * (-1 - n - 1) / 2) =
    1 + ((-1 - (n + j)) * (-1 - (n - j)) +
      (3 * (-1 - (n + j) + (-1 - (n - j))) ^ 2 +
        2 * (-1 - (n + j) + (-1 - (n - j)))) / 8) := by
  have hsum_eq : -1 - (n + j) + (-1 - (n - j)) = -2 * (n + 1) := by ring
  rw [hsum_eq]
  have hd2 : (2 : ℤ) ∣ (-1 - n) * (-1 - n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(-1 - (k + k)) * (-k - 1), by ring⟩
    · exact ⟨(-k - 1) * (-1 - (2 * k + 1) - 1), by ring⟩
  have hd8 : (8 : ℤ) ∣ 3 * (-2 * (n + 1)) ^ 2 + 2 * (-2 * (n + 1)) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
    · exact ⟨(k + 1) * (6 * k + 5), by ring⟩
  have h2 := Int.mul_ediv_cancel' hd2
  have h8 := Int.mul_ediv_cancel' hd8
  linarith

private lemma B_qexp_two (n j : ℤ) :
    (n + j) * (n - j) + (3 : ℤ) * ((-n) * (-n - 1) / 2) =
    (n + j) * (n - j) +
      (3 * (n + j + (n - j)) ^ 2 + 6 * (n + j + (n - j))) / 8 := by
  have hsum_eq : n + j + (n - j) = 2 * n := by ring
  rw [hsum_eq]
  have hd2 : (2 : ℤ) ∣ (-n) * (-n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(-k) * (-(k + k) - 1), by ring⟩
    · exact ⟨(-(2 * k + 1)) * (-k - 1), by ring⟩
  have hd8 : (8 : ℤ) ∣ 3 * (2 * n) ^ 2 + 6 * (2 * n) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨3 * k * (2 * k + 1), by ring⟩
    · exact ⟨3 * (2 * k + 1) * (k + 1), by ring⟩
  have h2 := Int.mul_ediv_cancel' hd2
  have h8 := Int.mul_ediv_cancel' hd8
  linarith

/-- **Theorem 10.5.4** (`p9:thm:B-coeff`, Hickerson Thm. 3.1).
For `0 < ‖q‖ < 1`:
1. `z ↦ B z q` is holomorphic on the annulus `‖q‖² < ‖z‖ < 1`.
2. For every `ρ` with `‖q‖² < ρ < 1`, the Laurent coefficient of `z¹` is `q * f₀(q)` and the
   Laurent coefficient of `z²` is `f₁(q)`. -/
theorem B_laurent_coefficients {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ B z q) (annulus (‖q‖ ^ 2) 1) ∧
    ∀ {ρ : ℝ}, ‖q‖ ^ 2 < ρ → ρ < 1 →
      laurentCoeff (fun z : ℂ ↦ B z q) 1 ρ = q * f0 q ∧
      laurentCoeff (fun z : ℂ ↦ B z q) 2 ρ = f1 q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  constructor
  · intro z hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans (pow_pos hq0 2) hz.1)
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 * Jprod 2 q) z :=
      (differentiableAt_id.pow 2).fun_mul (differentiableAt_const _)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ j (-w) q) z := by
      have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).differentiableAt
        (isOpen_compl_singleton.mem_nhds hzne)
      simpa only [pow_one, neg_one_mul] using h
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ j w (q ^ 3)) z :=
      (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds hzne)
    have h4 : DifferentiableAt ℂ (fun w : ℂ ↦ j w (q ^ 2)) z :=
      (j_zeros hq20 hq21).1.differentiableAt (isOpen_compl_singleton.mem_nhds hzne)
    have hj_ne : j z (q ^ 2) ≠ 0 :=
      j_ne_zero_of_norm_between hq20 hq21 (by rw [norm_pow]; exact hz.1) hz.2
    unfold B
    exact (((h1.fun_mul h2).fun_mul h3).fun_div h4 hj_ne).differentiableWithinAt
  · intro ρ hρq hρ1
    have hρ0 : 0 < ρ := lt_trans (pow_pos hq0 2) hρq
    have hρc_norm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hρc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    -- Rewrite `J₁ B(z) = z² * G(z)` where `G(z) = (J₁ J₂ j(-z, q) / j(z, q²)) * j(z, q³)`
    let G : ℂ → ℂ := fun z ↦ (Jprod 1 q * Jprod 2 q * j (-z) q / j z (q ^ 2)) * j z (q ^ 3)
    have hJB_eq : ∀ z : ℂ, Jprod 1 q * B z q = z ^ (2 : ℤ) * G z := fun z ↦ by
      simp only [B, G, zpow_ofNat]; ring
    have hcoeff_rel : ∀ k : ℤ, Jprod 1 q * laurentCoeff (fun z : ℂ ↦ B z q) k ρ =
        laurentCoeff G (k - 2) ρ := fun k ↦ by
      rw [← laurentCoeff_const_mul (Jprod 1 q) (fun z ↦ B z q) k ρ,
        show (fun z ↦ Jprod 1 q * B z q) = fun z ↦ z ^ (2 : ℤ) * G z from funext hJB_eq,
        laurentCoeff_mul_zpow G 2 k hρ0]
    -- Represent the first factor as `∑' n : ℤ, a n * z ^ n` via `(n, j) ↦ (n + j, n - j)`
    let h : ℤ × ℤ → ℂ := fun p ↦
      if sg (p.1 + p.2) = sg (p.1 - p.2) then
        sg (p.1 + p.2) * (-1 : ℂ) ^ (p.1 + p.2) * q ^ ((p.1 + p.2) * (p.1 - p.2)) else 0
    let a : ℤ → ℂ := fun n ↦ ∑' j : ℤ, h (n, j)
    let b : ℤ → ℂ := fun t ↦ (-1 : ℂ) ^ t * (q ^ 3) ^ (t * (t - 1) / 2)
    let φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + p.2, p.1 - p.2)
    have hφ_inj : Function.Injective φ := fun ⟨a1, b1⟩ ⟨a2, b2⟩ heq ↦ by
      simp only [φ, Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)
    have hpar_ρ := double_sum_parity_z hq0 hq1 (hρc_norm.symm ▸ hρq) (hρc_norm.symm ▸ hρ1)
    have hh_norm : Summable (fun p : ℤ × ℤ ↦ ‖h p‖ * ρ ^ p.1) := by
      have h1 := hpar_ρ.1.comp_injective hφ_inj
      refine h1.congr fun ⟨n, j⟩ ↦ ?_
      simp only [Function.comp_def, φ, h]
      have hpar : (n + j) % 2 = (n - j) % 2 := by omega
      have hmid : (n + j + (n - j)) / 2 = n := by omega
      by_cases hsg : sg (n + j) = sg (n - j)
      · simp only [hsg, hpar, and_self, ↓reduceIte, hmid, norm_mul, norm_zpow, hρc_norm]
      · simp only [hsg, false_and, ↓reduceIte, norm_zero, zero_mul]
    have hh_inner_norm : ∀ n : ℤ, Summable (fun j : ℤ ↦ ‖h (n, j)‖) := fun n ↦ by
      have hn := (hh_norm.comp_injective (Prod.mk_right_injective n)).mul_right (ρ ^ (-n))
      refine hn.congr fun j ↦ ?_
      simp only [Function.comp_def, mul_assoc, ← zpow_add₀ hρ0.ne', add_neg_cancel, zpow_zero, mul_one]
    have ha : Summable (fun n : ℤ ↦ ‖a n‖ * ρ ^ n) := by
      have houter : Summable (fun n : ℤ ↦ ∑' j : ℤ, ‖h (n, j)‖ * ρ ^ n) :=
        (hh_norm.hasSum.prod_fiberwise fun n ↦ ((hh_inner_norm n).mul_right (ρ ^ n)).hasSum).summable
      refine houter.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _))
        fun n ↦ ?_
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hh_inner_norm n)) (zpow_nonneg hρ0.le n)
    have hb : Summable (fun t : ℤ ↦ ‖b t‖ * ρ ^ t) := by
      refine (summable_norm_j_jtp hq30 hq31 hρc_ne).congr fun t ↦ ?_
      dsimp only [b]; rw [norm_mul, norm_zpow, hρc_norm]
    have hG_eq : ∀ z : ℂ, ‖z‖ = ρ →
        G z = (∑' n : ℤ, a n * z ^ n) * (∑' t : ℤ, b t * z ^ t) := by
      intro z hz
      have hzne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hρ0)
      have hpar_z := double_sum_parity_z hq0 hq1 (hz.symm ▸ hρq) (hz.symm ▸ hρ1)
      have hh_z : Summable (fun p : ℤ × ℤ ↦ h p * z ^ p.1) :=
        Summable.of_norm (hh_norm.congr fun p ↦ by rw [norm_mul, norm_zpow, hz])
      have hfac1 : Jprod 1 q * Jprod 2 q * j (-z) q / j z (q ^ 2) = ∑' n : ℤ, a n * z ^ n := by
        rw [← hpar_z.2]
        have hsub : Function.support (fun p : ℤ × ℤ ↦
            if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
              sg p.1 * (-1 : ℂ) ^ p.1 * q ^ (p.1 * p.2) * z ^ ((p.1 + p.2) / 2) else 0) ⊆
            Set.range φ := by
          intro ⟨r, s⟩ hp
          have hpar : r % 2 = s % 2 := by
            by_contra hne
            exact hp (by simp only [hne, and_false, ↓reduceIte])
          refine ⟨((r + s) / 2, (r - s) / 2), ?_⟩
          simp only [φ, Prod.mk.injEq]; omega
        rw [← hφ_inj.tsum_eq hsub]
        have hrew : (∑' p : ℤ × ℤ, (fun p : ℤ × ℤ ↦
              if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
                sg p.1 * (-1 : ℂ) ^ p.1 * q ^ (p.1 * p.2) * z ^ ((p.1 + p.2) / 2) else 0) (φ p)) =
            ∑' p : ℤ × ℤ, h p * z ^ p.1 := by
          refine tsum_congr fun ⟨n, j⟩ ↦ ?_
          simp only [φ, h]
          have hpar : (n + j) % 2 = (n - j) % 2 := by omega
          have hmid : (n + j + (n - j)) / 2 = n := by omega
          by_cases hsg : sg (n + j) = sg (n - j)
          · simp only [hsg, hpar, and_self, ↓reduceIte, hmid]
          · simp only [hsg, false_and, ↓reduceIte, zero_mul]
        rw [hrew, hh_z.tsum_prod' (fun n ↦ (Summable.of_norm (hh_inner_norm n)).mul_right (z ^ n))]
        exact tsum_congr fun n ↦ by simp only [a, tsum_mul_right]
      have hfac2 : j z (q ^ 3) = ∑' t : ℤ, b t * z ^ t := j_jtp hq30 hq31 hzne
      simp only [G, hfac1, hfac2]
    -- Helper: double sum `∑' n, a n * b (m - n) = ∑' p : ℤ × ℤ, h p * b (m - p.1)`
    have hcoeff_double : ∀ m : ℤ,
        laurentCoeff G m ρ = ∑' p : ℤ × ℤ, h p * b (m - p.1) := fun m ↦ by
      rw [laurentCoeff_of_bilateral_mul hρ0 ha hb hG_eq m]
      have hprod_m : Summable (fun p : ℤ × ℤ ↦ h p * b (m - p.1)) := by
        have h2d : Summable (fun q2 : (ℤ × ℤ) × ℤ ↦ (‖h q2.1‖ * ρ ^ q2.1.1) * (‖b q2.2‖ * ρ ^ q2.2)) :=
          hh_norm.mul_of_nonneg hb (fun p ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _))
            (fun t ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _))
        let ψ : ℤ × ℤ → (ℤ × ℤ) × ℤ := fun p ↦ (p, m - p.1)
        have hψ : Function.Injective ψ := fun p₁ p₂ heq ↦ (Prod.mk.inj heq).1
        have hnorm_m : Summable (fun p : ℤ × ℤ ↦ ‖h p * b (m - p.1)‖) := by
          refine ((h2d.comp_injective hψ).mul_right (ρ ^ (-m))).congr fun p ↦ ?_
          simp only [Function.comp_def, ψ, norm_mul]
          have hρp : ρ ^ p.1 * ρ ^ (m - p.1) * ρ ^ (-m) = 1 := by
            rw [← zpow_add₀ hρ0.ne', ← zpow_add₀ hρ0.ne', show p.1 + (m - p.1) + -m = 0 by ring,
              zpow_zero]
          calc ‖h p‖ * ρ ^ p.1 * (‖b (m - p.1)‖ * ρ ^ (m - p.1)) * ρ ^ (-m)
              = ‖h p‖ * ‖b (m - p.1)‖ * (ρ ^ p.1 * ρ ^ (m - p.1) * ρ ^ (-m)) := by ring
            _ = ‖h p‖ * ‖b (m - p.1)‖ := by rw [hρp, mul_one]
        exact Summable.of_norm hnorm_m
      rw [hprod_m.tsum_prod' (fun n ↦ (Summable.of_norm (hh_inner_norm n)).mul_right (b (m - n)))]
      exact tsum_congr fun n ↦ by simp only [a, tsum_mul_right]
    have hhecke := hecke_sg hq0 hq1
    constructor
    · -- `z^1` coefficient = `q * f₀(q)`
      apply mul_left_cancel₀ hJ1_ne
      rw [hcoeff_rel 1, show (1 : ℤ) - 2 = -1 by rfl, hcoeff_double (-1)]
      rw [show Jprod 1 q * (q * f0 q) = q * (Jprod 1 q * f0 q) by ring, hhecke.2.1, ← tsum_mul_left]
      -- Bijection `(n, j) ↦ (r', s') = (-1 - (n + j), -1 - (n - j))`
      let φ1 : ℤ × ℤ → ℤ × ℤ := fun p ↦ (-1 - (p.1 + p.2), -1 - (p.1 - p.2))
      have hφ1_inj : Function.Injective φ1 := fun ⟨a1, b1⟩ ⟨a2, b2⟩ heq ↦ by
        simp only [φ1, Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)
      have hsub1 : Function.support (fun p : ℤ × ℤ ↦
          q * (if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
            sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
              q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 2 * (p.1 + p.2)) / 8) else 0)) ⊆
          Set.range φ1 := by
        intro ⟨r', s'⟩ hp
        have hpar : r' % 2 = s' % 2 := by
          by_contra hne
          exact hp (by simp only [hne, and_false, ↓reduceIte, mul_zero])
        refine ⟨(-1 - (r' + s') / 2, -(r' - s') / 2), ?_⟩
        simp only [φ1, Prod.mk.injEq]; omega
      rw [← hφ1_inj.tsum_eq hsub1]
      refine tsum_congr fun ⟨n, j⟩ ↦ ?_
      simp only [φ1, h, b]
      have hpar : (-1 - (n + j)) % 2 = (-1 - (n - j)) % 2 := by omega
      have hsg_iff : (sg (-1 - (n + j)) = sg (-1 - (n - j))) ↔ (sg (n + j) = sg (n - j)) := by
        rw [sg_neg_one_sub, sg_neg_one_sub, neg_inj]
      by_cases hsg : sg (n + j) = sg (n - j)
      · have hsg' : sg (-1 - (n + j)) = sg (-1 - (n - j)) := hsg_iff.mpr hsg
        simp only [hsg, hsg', hpar, and_self, ↓reduceIte, sg_neg_one_sub]
        have hm1_ne : (-1 : ℂ) ≠ 0 := by norm_num
        have hsign : (-1 : ℂ) ^ (n + j) * (-1 : ℂ) ^ (-1 - n) =
            -((-1 : ℂ) ^ ((-1 - (n + j) - (-1 - (n - j))) / 2)) := by
          have h1 : (-1 - (n + j) - (-1 - (n - j))) / 2 = -j := by omega
          rw [h1, ← zpow_add₀ hm1_ne, show n + j + (-1 - n) = j - 1 by ring,
            zpow_sub_one₀ hm1_ne, show (-1 : ℂ)⁻¹ = -1 by norm_num, neg_one_zpow_neg]
          ring
        have hqpow : q ^ ((n + j) * (n - j)) * (q ^ 3) ^ ((-1 - n) * (-1 - n - 1) / 2) =
            q * q ^ ((-1 - (n + j)) * (-1 - (n - j)) +
              (3 * (-1 - (n + j) + (-1 - (n - j))) ^ 2 +
                2 * (-1 - (n + j) + (-1 - (n - j)))) / 8) := by
          rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hqne, Nat.cast_ofNat, B_qexp_one,
            zpow_add₀ hqne, zpow_one]
        calc sg (n - j) * (-1 : ℂ) ^ (n + j) * q ^ ((n + j) * (n - j)) *
                ((-1 : ℂ) ^ (-1 - n) * (q ^ 3) ^ ((-1 - n) * (-1 - n - 1) / 2))
            = sg (n - j) * ((-1 : ℂ) ^ (n + j) * (-1 : ℂ) ^ (-1 - n)) *
                (q ^ ((n + j) * (n - j)) * (q ^ 3) ^ ((-1 - n) * (-1 - n - 1) / 2)) := by ring
          _ = sg (n - j) * -((-1 : ℂ) ^ ((-1 - (n + j) - (-1 - (n - j))) / 2)) *
                (q * q ^ ((-1 - (n + j)) * (-1 - (n - j)) +
                  (3 * (-1 - (n + j) + (-1 - (n - j))) ^ 2 +
                    2 * (-1 - (n + j) + (-1 - (n - j)))) / 8)) := by rw [hsign, hqpow]
          _ = q * (-sg (n - j) * (-1 : ℂ) ^ ((-1 - (n + j) - (-1 - (n - j))) / 2) *
                q ^ ((-1 - (n + j)) * (-1 - (n - j)) +
                  (3 * (-1 - (n + j) + (-1 - (n - j))) ^ 2 +
                    2 * (-1 - (n + j) + (-1 - (n - j)))) / 8)) := by ring
      · have hsg' : ¬ sg (-1 - (n + j)) = sg (-1 - (n - j)) := fun hh ↦ hsg (hsg_iff.mp hh)
        simp only [hsg, hsg', false_and, ↓reduceIte, zero_mul, mul_zero]
    · -- `z^2` coefficient = `f₁(q)`
      apply mul_left_cancel₀ hJ1_ne
      rw [hcoeff_rel 2, sub_self, hcoeff_double 0, hhecke.2.2.2]
      have hsub2 : Function.support (fun p : ℤ × ℤ ↦
          if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
            sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
              q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + 6 * (p.1 + p.2)) / 8) else 0) ⊆
          Set.range φ := by
        intro ⟨r, s⟩ hp
        have hpar : r % 2 = s % 2 := by
          by_contra hne
          exact hp (by simp only [hne, and_false, ↓reduceIte])
        refine ⟨((r + s) / 2, (r - s) / 2), ?_⟩
        simp only [φ, Prod.mk.injEq]; omega
      rw [← hφ_inj.tsum_eq hsub2]
      refine tsum_congr fun ⟨n, j⟩ ↦ ?_
      simp only [φ, h, b, zero_sub]
      have hpar : (n + j) % 2 = (n - j) % 2 := by omega
      by_cases hsg : sg (n + j) = sg (n - j)
      · simp only [hsg, hpar, and_self, ↓reduceIte]
        have hm1_ne : (-1 : ℂ) ≠ 0 := by norm_num
        have hsign : (-1 : ℂ) ^ (n + j) * (-1 : ℂ) ^ (-n) =
            (-1 : ℂ) ^ ((n + j - (n - j)) / 2) := by
          rw [← zpow_add₀ hm1_ne]
          congr 1; omega
        have hqpow : q ^ ((n + j) * (n - j)) * (q ^ 3) ^ ((-n) * (-n - 1) / 2) =
            q ^ ((n + j) * (n - j) +
              (3 * (n + j + (n - j)) ^ 2 + 6 * (n + j + (n - j))) / 8) := by
          rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hqne, Nat.cast_ofNat, B_qexp_two]
        calc sg (n - j) * (-1 : ℂ) ^ (n + j) * q ^ ((n + j) * (n - j)) *
                ((-1 : ℂ) ^ (-n) * (q ^ 3) ^ ((-n) * (-n - 1) / 2))
            = sg (n - j) * ((-1 : ℂ) ^ (n + j) * (-1 : ℂ) ^ (-n)) *
                (q ^ ((n + j) * (n - j)) * (q ^ 3) ^ ((-n) * (-n - 1) / 2)) := by ring
          _ = sg (n - j) * (-1 : ℂ) ^ ((n + j - (n - j)) / 2) *
                q ^ ((n + j) * (n - j) +
                  (3 * (n + j + (n - j)) ^ 2 + 6 * (n + j + (n - j))) / 8) := by rw [hsign, hqpow]
      · simp only [hsg, false_and, ↓reduceIte, zero_mul]

end MockTheta.MockThetaConjectures.Hickerson
