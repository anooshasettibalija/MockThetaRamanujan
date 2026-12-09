import Mathlib
import MockTheta.FifthOrderVector.Theta
import MockTheta.FifthOrder.Defs
import MockTheta.FifthOrder.Cancel
import MockTheta.MockThetaConjectures.TenIdentities

/-!
# The fifth order combinations: theta monomials and finite image

Chapter 11 of the TeX: The Fifth Order Vector Is Congruence-Modular.
TeX sections: §11.4 The six combinations as sums of theta monomials; §11.5 Finite index and
finite image.

Proves the building blocks of the fifth order theta-product identities (`p13:lem:blocks`), that
the four combinations `A₁..A₄` are sums of theta monomials (`p13:prop:four`,
`p13:prop:monomials`), and defines the six components `C₁..C₆` of `F₅` (`p13:def:Cj`). Proves the
change of variable `τ ↦ τ/2`, finite-index modularity of the six components (`p13:thm:fin`,
`p13:cor:six`), their linear independence (`p13:lem:indep`), the slash matrices `R(γ)`
(`p13:lem:Rgamma`), and finiteness of the image of `⟨T, S⟩` (`p13:thm:finiteimage`).

## Main declarations
* `MockTheta.FifthOrderVector.Theta.slash_half_variable` — change of variable `τ ↦ τ/2`.
* `MockTheta.FifthOrderVector.Fifth.blocks`, `six_products` — the building blocks.
* `MockTheta.FifthOrderVector.Fifth.A1` … `A4`, `terms_are_monomials` — the four combinations.
* `MockTheta.FifthOrderVector.Fifth.component`, `component_eq_A` — the six components.
* `MockTheta.FifthOrderVector.Fifth.six_forms_finite_index`, `six_forms_finite_index_cor` — finite index.
* `MockTheta.FifthOrderVector.Fifth.six_independent` — linear independence.
* `MockTheta.FifthOrderVector.Fifth.R_gamma`, `rho_finite` — slash matrices and finite image.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `11.4.1`, `11.4.2`,
`11.4.3`, `11.5.1`, `11.5.2`, `11.5.3`, `11.5.4`, `11.5.5`, `11.5.6`, `11.5.8`.
-/

open Complex Real Matrix
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.SeventeenFunctions.Fifth (f0 f1 F0 F1 psi0 psi1 phi0 phi1)
open MockTheta.BaileyChain (qPochhammerInf)
open MockTheta.MockThetaConjectures.Hickerson (Jprod rrG rrH theta4 psiTheta)
open MockTheta.FifthOrderVector.Theta

namespace MockTheta.FifthOrderVector.Theta

/-- Helper: `τ ↦ τ / 2` on `ℍ`. -/
noncomputable def halfUHP (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩

/-- Helper: `τ ↦ (τ + 1) / 2` on `ℍ`. -/
noncomputable def halfAddOneUHP (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + 1) / 2, by simpa using half_pos τ.im_pos⟩

/-- Helper: preimage of a finite-index subgroup along any group homomorphism has finite index. -/
private lemma finiteIndex_comap_hom {G H : Type*} [Group G] [Group H]
    (f : G →* H) (K : Subgroup H) [K.FiniteIndex] : (K.comap f).FiniteIndex := by
  haveI : Finite (H ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let q : G ⧸ K.comap f → H ⧸ K :=
    Quotient.lift (fun g ↦ (f g : H ⧸ K)) fun a b hab ↦ by
      have hab' : a⁻¹ * b ∈ K.comap f := (QuotientGroup.leftRel_apply).mp hab
      rw [QuotientGroup.eq]
      simpa [Subgroup.mem_comap, map_mul, map_inv] using hab'
  have hq_inj : Function.Injective q := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        have h' : (f a : H ⧸ K) = (f b : H ⧸ K) := hxy
        rw [QuotientGroup.eq] at h'
        change (a : G ⧸ K.comap f) = (b : G ⧸ K.comap f)
        rw [QuotientGroup.eq]
        simpa [Subgroup.mem_comap, map_mul, map_inv] using h'
  haveI : Finite (G ⧸ K.comap f) := Finite.of_injective q hq_inj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Lemma 11.5.2** (`p13:lem:conj`). Change of variable `B(τ) = A(τ / 2)` preserves modularity on
a finite-index subgroup with a finite-image multiplier, and so does `B | T`. -/
theorem slash_half_variable (A : ℍ → ℂ) (ΓA : Subgroup SL(2, ℤ)) [ΓA.FiniteIndex]
    (ε : ΓA → ℂˣ) (hε_fin : (Set.range ε).Finite)
    (hA : ∀ (γ : ΓA) (τ : ℍ), slashHalf A γ.1 τ = (ε γ : ℂ) * A τ) :
    let B : ℍ → ℂ := fun τ ↦ A (halfUHP τ)
    ∃ (ΓB : Subgroup SL(2, ℤ)) (εB : ΓB → ℂˣ),
      ΓB.FiniteIndex ∧
      (Set.range εB).Finite ∧
      (∀ (γ : ΓB),
        Even (γ.1 0 1) ∧
        ∃ γ'' : ΓA,
          γ''.1 0 0 = γ.1 0 0 ∧
          2 * γ''.1 0 1 = γ.1 0 1 ∧
          γ''.1 1 0 = 2 * γ.1 1 0 ∧
          γ''.1 1 1 = γ.1 1 1 ∧
          εB γ = ε γ'') ∧
      (∀ (γ : ΓB) (τ : ℍ), slashHalf B γ.1 τ = (εB γ : ℂ) * B τ) ∧
      ∃ (ΓBT : Subgroup SL(2, ℤ)) (εBT : ΓBT → ℂˣ),
        ΓBT.FiniteIndex ∧
        (Set.range εBT).Finite ∧
        (∀ γ : SL(2, ℤ), γ ∈ ΓBT ↔ ModularGroup.T * γ * ModularGroup.T⁻¹ ∈ ΓB) ∧
        ∀ (γ : ΓBT) (τ : ℍ),
          slashHalf (slashHalf B ModularGroup.T) γ.1 τ =
            (εBT γ : ℂ) * slashHalf B ModularGroup.T τ := by
  intro B
  -- `Γ0_upper = {γ ∈ SL(2, ℤ) | Even (γ 0 1)}` has finite index (contains `ker(SL(2, ℤ) → SL(2, ZMod 2))`)
  let Γ0u : Subgroup SL(2, ℤ) :=
    { carrier := {γ : SL(2, ℤ) | Even (γ 0 1)}
      one_mem' := by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change Even ((g₁ * g₂) 0 1)
        have hmul : (g₁ * g₂) 0 1 = g₁ 0 0 * g₂ 0 1 + g₁ 0 1 * g₂ 1 1 := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hmul]
        exact (h₂.mul_left _).add (h₁.mul_right _)
      inv_mem' := fun {g} hg ↦ by
        change Even (g⁻¹ 0 1)
        have hinv : g⁻¹ 0 1 = -(g 0 1) := by
          have := Matrix.SpecialLinearGroup.SL2_inv_expl g
          rw [show g⁻¹ 0 1 = g⁻¹.1 0 1 from rfl, this]; rfl
        rw [hinv]; exact hg.neg }
  have hΓ0u_fi : Γ0u.FiniteIndex := by
    let red : SL(2, ℤ) →* SL(2, ZMod 2) :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
    haveI : red.ker.FiniteIndex := Subgroup.finiteIndex_ker red
    have hle : red.ker ≤ Γ0u := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      have h01 : (g 0 1 : ZMod 2) = 0 := by
        have := congrArg (fun M : SL(2, ZMod 2) ↦ M 0 1) hg
        simpa [red] using this
      have hdvd : (2 : ℤ) ∣ g 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 1) 2).mp h01
      exact even_iff_two_dvd.mpr hdvd
    exact Subgroup.finiteIndex_of_le hle
  -- Homomorphism `φ : Γ0u →* SL(2, ℤ)` sending `![a, b; c, d] ↦ !![a, b/2; 2c, d]`
  let φ : Γ0u →* SL(2, ℤ) :=
    { toFun := fun g ↦
        ⟨!![g.1 0 0, g.1 0 1 / 2; 2 * g.1 1 0, g.1 1 1], by
          rw [Matrix.det_fin_two_of]
          have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
            have h := g.1.2; rw [Matrix.det_fin_two] at h; exact h
          have hb : 2 * (g.1 0 1 / 2) = g.1 0 1 :=
            Int.mul_ediv_cancel' (even_iff_two_dvd.mp g.2)
          linear_combination hdet + g.1 1 0 * (-hb)⟩
      map_one' := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      map_mul' := fun g₁ g₂ ↦ by
        have hb₁ : 2 * (g₁.1 0 1 / 2) = g₁.1 0 1 :=
          Int.mul_ediv_cancel' (even_iff_two_dvd.mp g₁.2)
        have hb₂ : 2 * (g₂.1 0 1 / 2) = g₂.1 0 1 :=
          Int.mul_ediv_cancel' (even_iff_two_dvd.mp g₂.2)
        ext i j
        change !![(g₁.1 * g₂.1) 0 0, (g₁.1 * g₂.1) 0 1 / 2;
          2 * (g₁.1 * g₂.1) 1 0, (g₁.1 * g₂.1) 1 1] i j =
          (!![g₁.1 0 0, g₁.1 0 1 / 2; 2 * g₁.1 1 0, g₁.1 1 1] *
           !![g₂.1 0 0, g₂.1 0 1 / 2; 2 * g₂.1 1 0, g₂.1 1 1]) i j
        match i, j with
        | 0, 0 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons]
          linear_combination -(g₂.1 1 0 * hb₁)
        | 0, 1 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons]
          have hsum : g₁.1 0 0 * g₂.1 0 1 + g₁.1 0 1 * g₂.1 1 1 =
              2 * (g₁.1 0 0 * (g₂.1 0 1 / 2) + g₁.1 0 1 / 2 * g₂.1 1 1) := by
            linear_combination -(g₁.1 0 0 * hb₂) - g₂.1 1 1 * hb₁
          rw [hsum, Int.mul_ediv_cancel_left _ (by norm_num)]
        | 1, 0 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons]
          ring
        | 1, 1 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons]
          linear_combination -(g₁.1 1 0 * hb₂) }
  let K : Subgroup Γ0u := ΓA.comap φ
  let ΓB : Subgroup SL(2, ℤ) := K.map Γ0u.subtype
  haveI : K.FiniteIndex := finiteIndex_comap_hom φ ΓA
  have hΓB_fi : ΓB.FiniteIndex := by
    have hle : ΓB ≤ Γ0u := Subgroup.map_subtype_le K
    have hrel : ΓB.relIndex Γ0u = K.index := by
      unfold Subgroup.relIndex
      have hsub : ΓB.subgroupOf Γ0u = K := by ext x; simp [ΓB, Subgroup.mem_subgroupOf]
      rw [hsub]
    have hmul : ΓB.relIndex Γ0u * Γ0u.index = ΓB.index := Subgroup.relIndex_mul_index hle
    refine ⟨?_⟩
    rw [← hmul, hrel]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hΓ0u_fi.index_ne_zero
  have hΓB_even : ∀ γ : ΓB, Even (γ.1 0 1) := fun γ ↦ by
    rcases γ.2 with ⟨g, _, h⟩; rw [← h]; exact g.2
  have hΓB_mem : ∀ γ : ΓB, φ ⟨γ.1, hΓB_even γ⟩ ∈ ΓA := fun γ ↦ by
    rcases γ.2 with ⟨g, hg, h⟩
    have hge : g = ⟨γ.1, hΓB_even γ⟩ := Subtype.ext h
    rw [← hge]; exact hg
  let εB : ΓB → ℂˣ := fun γ ↦ ε ⟨φ ⟨γ.1, hΓB_even γ⟩, hΓB_mem γ⟩
  have hεB_fin : (Set.range εB).Finite := by
    refine hε_fin.subset ?_
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨φ ⟨γ.1, hΓB_even γ⟩, hΓB_mem γ⟩, rfl⟩
  have hΓB_entries : ∀ γ : ΓB,
      Even (γ.1 0 1) ∧
      ∃ γ'' : ΓA,
        γ''.1 0 0 = γ.1 0 0 ∧
        2 * γ''.1 0 1 = γ.1 0 1 ∧
        γ''.1 1 0 = 2 * γ.1 1 0 ∧
        γ''.1 1 1 = γ.1 1 1 ∧
        εB γ = ε γ'' := fun γ ↦ by
    refine ⟨hΓB_even γ, ⟨φ ⟨γ.1, hΓB_even γ⟩, hΓB_mem γ⟩, rfl, ?_, rfl, rfl, rfl⟩
    exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp (hΓB_even γ))
  have hB_slash : ∀ (γ : ΓB) (τ : ℍ), slashHalf B γ.1 τ = (εB γ : ℂ) * B τ := fun γ τ ↦ by
    obtain ⟨_, γ'', h00, h01, h10, h11, hεeq⟩ := hΓB_entries γ
    have hact : halfUHP (γ.1 • τ) = γ''.1 • halfUHP τ := by
      ext
      change ((γ.1 • τ : ℍ) : ℂ) / 2 = ((γ''.1 • halfUHP τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      change (((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) /
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) / 2 =
        ((γ''.1 0 0 : ℂ) * ((τ : ℂ) / 2) + (γ''.1 0 1 : ℂ)) /
          ((γ''.1 1 0 : ℂ) * ((τ : ℂ) / 2) + (γ''.1 1 1 : ℂ))
      have h00C : (γ''.1 0 0 : ℂ) = (γ.1 0 0 : ℂ) := by exact_mod_cast h00
      have h01C : 2 * (γ''.1 0 1 : ℂ) = (γ.1 0 1 : ℂ) := by exact_mod_cast h01
      have h10C : (γ''.1 1 0 : ℂ) = 2 * (γ.1 1 0 : ℂ) := by exact_mod_cast h10
      have h11C : (γ''.1 1 1 : ℂ) = (γ.1 1 1 : ℂ) := by exact_mod_cast h11
      have hden : (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ.1 τ
      rw [h00C, ← h01C, h10C, h11C]
      field_simp [hden]
    have hden_eq : (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) =
        (γ''.1 1 0 : ℂ) * ((halfUHP τ : ℍ) : ℂ) + (γ''.1 1 1 : ℂ) := by
      change (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) =
        (γ''.1 1 0 : ℂ) * ((τ : ℂ) / 2) + (γ''.1 1 1 : ℂ)
      have h10C : (γ''.1 1 0 : ℂ) = 2 * (γ.1 1 0 : ℂ) := by exact_mod_cast h10
      have h11C : (γ''.1 1 1 : ℂ) = (γ.1 1 1 : ℂ) := by exact_mod_cast h11
      rw [h10C, h11C]; ring
    calc
      slashHalf B γ.1 τ
          = (sqrtBranch ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)))⁻¹ * A (halfUHP (γ.1 • τ)) := rfl
      _ = (sqrtBranch ((γ''.1 1 0 : ℂ) * ((halfUHP τ : ℍ) : ℂ) + (γ''.1 1 1 : ℂ)))⁻¹ *
            A (γ''.1 • halfUHP τ) := by rw [hact, hden_eq]
      _ = slashHalf A γ''.1 (halfUHP τ) := rfl
      _ = (ε γ'' : ℂ) * A (halfUHP τ) := hA γ'' (halfUHP τ)
      _ = (εB γ : ℂ) * B τ := by rw [hεeq]
  -- Now `B | T` on `ΓBT = T⁻¹ ΓB T`
  let ΓBT : Subgroup SL(2, ℤ) := ΓB.comap (MulAut.conj ModularGroup.T : SL(2, ℤ) →* SL(2, ℤ))
  haveI : ΓB.FiniteIndex := hΓB_fi
  have hΓBT_fi : ΓBT.FiniteIndex := finiteIndex_comap_hom _ ΓB
  have hΓBT_iff : ∀ γ : SL(2, ℤ), γ ∈ ΓBT ↔ ModularGroup.T * γ * ModularGroup.T⁻¹ ∈ ΓB :=
    fun γ ↦ Iff.rfl
  let signUnit : ℂ → ℂˣ := fun z ↦ if z = 1 then 1 else -1
  have hsignUnit : ∀ z : ℂ, (z = 1 ∨ z = -1) → (signUnit z : ℂ) = z := by
    intro z hz
    rcases hz with rfl | rfl
    · simp [signUnit]
    · simp [signUnit]; norm_num
  let εBT : ΓBT → ℂˣ := fun γ ↦
    let γ' : ΓB := ⟨ModularGroup.T * γ.1 * ModularGroup.T⁻¹, γ.2⟩
    signUnit (kappa ModularGroup.T γ.1) * signUnit (kappa γ'.1 ModularGroup.T) * εB γ'
  have hεBT_fin : (Set.range εBT).Finite := by
    refine (hεB_fin.union (hεB_fin.image fun x : ℂˣ ↦ -x)).subset ?_
    rintro _ ⟨γ, rfl⟩
    dsimp only [εBT]
    let γ' : ΓB := ⟨ModularGroup.T * γ.1 * ModularGroup.T⁻¹, γ.2⟩
    have h1 : signUnit (kappa ModularGroup.T γ.1) = 1 ∨ signUnit (kappa ModularGroup.T γ.1) = -1 := by
      dsimp only [signUnit]; split_ifs <;> simp
    have h2 : signUnit (kappa γ'.1 ModularGroup.T) = 1 ∨ signUnit (kappa γ'.1 ModularGroup.T) = -1 := by
      dsimp only [signUnit]; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; change signUnit _ * signUnit _ * εB γ' ∈ _; rw [h1, h2]; exact ⟨γ', by simp⟩
    · right; change signUnit _ * signUnit _ * εB γ' ∈ _; rw [h1, h2]; exact ⟨εB γ', ⟨γ', rfl⟩, by simp⟩
    · right; change signUnit _ * signUnit _ * εB γ' ∈ _; rw [h1, h2]; exact ⟨εB γ', ⟨γ', rfl⟩, by simp⟩
    · left; change signUnit _ * signUnit _ * εB γ' ∈ _; rw [h1, h2]; exact ⟨γ', by simp⟩
  have hBT_slash : ∀ (γ : ΓBT) (τ : ℍ),
      slashHalf (slashHalf B ModularGroup.T) γ.1 τ =
        (εBT γ : ℂ) * slashHalf B ModularGroup.T τ := fun γ τ ↦ by
    let γ' : ΓB := ⟨ModularGroup.T * γ.1 * ModularGroup.T⁻¹, γ.2⟩
    have hc1 := slash_cocycle ModularGroup.T γ.1
    have hc2 := slash_cocycle γ'.1 ModularGroup.T
    have hmul_eq : ModularGroup.T * γ.1 = γ'.1 * ModularGroup.T := by
      simp [γ', mul_assoc]
    have hk2_sq : kappa γ'.1 ModularGroup.T * kappa γ'.1 ModularGroup.T = 1 := by
      rcases hc2.1 with h | h <;> rw [h] <;> norm_num
    have hstep1 : slashHalf (slashHalf B ModularGroup.T) γ.1 τ =
        kappa ModularGroup.T γ.1 * slashHalf B (γ'.1 * ModularGroup.T) τ := by
      rw [← hmul_eq]; exact hc1.2 B τ
    have hstep2 : slashHalf B (γ'.1 * ModularGroup.T) τ =
        kappa γ'.1 ModularGroup.T * slashHalf (slashHalf B γ'.1) ModularGroup.T τ := by
      have h := hc2.2 B τ
      calc
        slashHalf B (γ'.1 * ModularGroup.T) τ
            = (kappa γ'.1 ModularGroup.T * kappa γ'.1 ModularGroup.T) *
                slashHalf B (γ'.1 * ModularGroup.T) τ := by rw [hk2_sq, one_mul]
        _ = kappa γ'.1 ModularGroup.T *
              (kappa γ'.1 ModularGroup.T * slashHalf B (γ'.1 * ModularGroup.T) τ) := by ring
        _ = kappa γ'.1 ModularGroup.T * slashHalf (slashHalf B γ'.1) ModularGroup.T τ := by rw [← h]
    have hstep3 : slashHalf (slashHalf B γ'.1) ModularGroup.T τ =
        (εB γ' : ℂ) * slashHalf B ModularGroup.T τ := by
      have hfun : slashHalf B γ'.1 = fun w ↦ (εB γ' : ℂ) * B w := funext (hB_slash γ')
      rw [hfun]; unfold slashHalf; ring
    rw [hstep1, hstep2, hstep3]
    have hu1 : (signUnit (kappa ModularGroup.T γ.1) : ℂ) = kappa ModularGroup.T γ.1 :=
      hsignUnit _ hc1.1
    have hu2 : (signUnit (kappa γ'.1 ModularGroup.T) : ℂ) = kappa γ'.1 ModularGroup.T :=
      hsignUnit _ hc2.1
    change _ = ((signUnit (kappa ModularGroup.T γ.1) : ℂ) *
      (signUnit (kappa γ'.1 ModularGroup.T) : ℂ) * (εB γ' : ℂ)) * slashHalf B ModularGroup.T τ
    rw [hu1, hu2]; ring
  exact ⟨ΓB, εB, hΓB_fi, hεB_fin, hΓB_entries, hB_slash,
    ΓBT, εBT, hΓBT_fi, hεBT_fin, hΓBT_iff, hBT_slash⟩

end MockTheta.FifthOrderVector.Theta

namespace MockTheta.FifthOrderVector.Fifth

/-! ### Section 11.4: Building blocks and the four combinations `A₁..A₄` -/

/-- `θ_{5a}(q) = (q, q⁴, q⁵; q⁵)_∞` (Lemma `p13:lem:blocks`). -/
noncomputable def theta5a (q : ℂ) : ℂ :=
  qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 5)

/-- `θ_{5b}(q) = (q², q³, q⁵; q⁵)_∞` (Lemma `p13:lem:blocks`). -/
noncomputable def theta5b (q : ℂ) : ℂ :=
  qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 5)

/-- `S₄(q) = ∑_{n ∈ ℤ} (-1)^n q^{5n² + 4n}` (§11.4). -/
noncomputable def S4 (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (5 * n ^ 2 + 4 * n)

/-- `S₂(q) = ∑_{n ∈ ℤ} (-1)^n q^{5n² + 2n}` (§11.4). -/
noncomputable def S2 (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (5 * n ^ 2 + 2 * n)

private lemma ee_norm_pos (τ : ℍ) : 0 < ‖ee (τ : ℂ)‖ :=
  norm_pos_iff.mpr (Complex.exp_ne_zero _)

private lemma ee_norm_lt_one (τ : ℍ) : ‖ee (τ : ℂ)‖ < 1 := by
  unfold ee
  rw [Complex.norm_exp]
  have hre : (2 * (π : ℂ) * I * (τ : ℂ)).re = -2 * π * (τ : ℂ).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have him : 0 < (τ : ℂ).im := τ.2
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, him])

private lemma ee_int_half (n : ℤ) : ee ((n : ℂ) / 2) = (-1 : ℂ) ^ n := by
  unfold ee
  have h : 2 * (π : ℂ) * I * ((n : ℂ) / 2) = (n : ℂ) * ((π : ℂ) * I) := by ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma ee_zpow (z : ℂ) (n : ℤ) : ee z ^ n = ee ((n : ℂ) * z) := by
  unfold ee
  rw [← Complex.exp_int_mul]
  congr 1; ring

private lemma ee_pow (z : ℂ) (n : ℕ) : ee z ^ n = ee ((n : ℂ) * z) := by
  simpa only [zpow_natCast, Int.cast_natCast] using ee_zpow z (n : ℤ)

/-- **Lemma 11.4.1** (`p13:lem:blocks`). Theta form and non-vanishing of the building blocks
`J_k`, `θ_{5a}`, `θ_{5b}`, `ϑ₄(q⁵)`, `S₄`, `S₂`, `G`, `H`, `ψ(q^k)` on `ℍ`. -/
theorem blocks (τ : ℍ) :
    let q : ℂ := ee (τ : ℂ)
    (∀ k : ℕ, 0 < k →
      Jprod k q = ee (1 / 12 - (k : ℂ) * (τ : ℂ) / 24) *
        thetaChar (-(1 / 6)) (1 / 2) ((3 * k : ℂ) * (τ : ℂ))) ∧
    theta5a q = ee (3 / 20 - 9 * (τ : ℂ) / 40) *
      thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)) ∧
    theta5b q = ee (1 / 20 - (τ : ℂ) / 40) *
      thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)) ∧
    theta4 (q ^ 5) = thetaChar 0 (1 / 2) (10 * (τ : ℂ)) ∧
    S4 q = ee (-(1 / 5) - 4 * (τ : ℂ) / 5) *
      thetaChar (2 / 5) (1 / 2) (10 * (τ : ℂ)) ∧
    S2 q = ee (-(1 / 10) - (τ : ℂ) / 5) *
      thetaChar (1 / 5) (1 / 2) (10 * (τ : ℂ)) ∧
    rrG q = Jprod 5 q / theta5a q ∧
    rrH q = Jprod 5 q / theta5b q ∧
    (∀ k : ℕ, 0 < k → psiTheta (q ^ k) = Jprod (2 * k) q ^ 2 / Jprod k q) ∧
    (∀ k : ℕ, 0 < k → Jprod k q ≠ 0) ∧
    theta5a q ≠ 0 ∧
    theta5b q ≠ 0 := by
  intro q
  have hq0 : 0 < ‖q‖ := ee_norm_pos τ
  have hq1 : ‖q‖ < 1 := ee_norm_lt_one τ
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqpow0 : ∀ k : ℕ, 0 < ‖q ^ k‖ := fun k ↦ by rw [norm_pow]; exact pow_pos hq0 k
  have hqpow1 : ∀ k : ℕ, 0 < k → ‖q ^ k‖ < 1 := fun k hk ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hk.ne'
  have hq5_1 : ‖q ^ 5‖ < 1 := hqpow1 5 (by norm_num)
  have h2dvd_pent : ∀ n : ℤ, (2 : ℤ) ∣ n * (3 * n - 1) := fun n ↦ by
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) - 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩
  have h2dvd_tri : ∀ n : ℤ, (2 : ℤ) ∣ n * (n - 1) := fun n ↦ by
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by ring⟩
  have hJ_eq : ∀ k : ℕ, 0 < k →
      Jprod k q = ee (1 / 12 - (k : ℂ) * (τ : ℂ) / 24) *
        thetaChar (-(1 / 6)) (1 / 2) ((3 * k : ℂ) * (τ : ℂ)) := fun k hk ↦ by
    have hp := (MockTheta.MockThetaConjectures.Hickerson.pentagonal_j (hqpow0 k) (hqpow1 k hk)).1
    have hJk : Jprod k q = Jprod 1 (q ^ k) := by simp [Jprod]
    rw [hJk, ← hp]
    unfold thetaChar
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hd := Int.mul_ediv_cancel' (h2dvd_pent n)
    have hdivC : (((n * (3 * n - 1) / 2 : ℤ) : ℂ)) = (n : ℂ) * (3 * (n : ℂ) - 1) / 2 := by
      have hdC : (2 : ℂ) * (((n * (3 * n - 1) / 2 : ℤ) : ℂ)) = (n : ℂ) * (3 * (n : ℂ) - 1) := by
        exact_mod_cast hd
      linear_combination (1 / 2 : ℂ) * hdC
    rw [← ee_int_half n, show q ^ k = ee ((k : ℂ) * (τ : ℂ)) from ee_pow (τ : ℂ) k, ee_zpow]
    simp only [ee, ← Complex.exp_add]
    congr 1; push_cast; rw [hdivC]; ring
  have h5a_eq : theta5a q = ee (3 / 20 - 9 * (τ : ℂ) / 40) *
      thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)) := by
    have hjtp := MockTheta.BaileyChain.jacobiTripleProduct hqne hq5_1
    have hdiv : q ^ 5 / q = q ^ 4 := by field_simp [hqne]
    rw [hdiv] at hjtp
    change qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 5) = _
    rw [← hjtp]
    unfold thetaChar
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hnn : 0 ≤ n * (n - 1) / 2 :=
      Int.ediv_nonneg (by rcases le_or_gt n 0 with h | h <;> nlinarith) (by norm_num)
    have htn : ((n * (n - 1) / 2).toNat : ℤ) = n * (n - 1) / 2 := Int.toNat_of_nonneg hnn
    have hd := Int.mul_ediv_cancel' (h2dvd_tri n)
    have hdivC : (((n * (n - 1) / 2 : ℤ) : ℂ)) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
      have hdC : (2 : ℂ) * (((n * (n - 1) / 2 : ℤ) : ℂ)) = (n : ℂ) * ((n : ℂ) - 1) := by
        exact_mod_cast hd
      linear_combination (1 / 2 : ℂ) * hdC
    rw [← zpow_natCast (q ^ 5), htn, ← ee_int_half n,
      show q ^ 5 = ee ((5 : ℂ) * (τ : ℂ)) from by simpa using ee_pow (τ : ℂ) 5,
      ee_zpow, show q ^ n = ee ((n : ℂ) * (τ : ℂ)) from ee_zpow (τ : ℂ) n]
    simp only [ee, ← Complex.exp_add]
    congr 1; push_cast; rw [hdivC]; ring
  have h5b_eq : theta5b q = ee (1 / 20 - (τ : ℂ) / 40) *
      thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)) := by
    have hjtp := MockTheta.BaileyChain.jacobiTripleProduct (pow_ne_zero 2 hqne) hq5_1
    have hdiv : q ^ 5 / q ^ 2 = q ^ 3 := by field_simp [hqne]
    rw [hdiv] at hjtp
    change qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 5) = _
    rw [← hjtp]
    unfold thetaChar
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hnn : 0 ≤ n * (n - 1) / 2 :=
      Int.ediv_nonneg (by rcases le_or_gt n 0 with h | h <;> nlinarith) (by norm_num)
    have htn : ((n * (n - 1) / 2).toNat : ℤ) = n * (n - 1) / 2 := Int.toNat_of_nonneg hnn
    have hd := Int.mul_ediv_cancel' (h2dvd_tri n)
    have hdivC : (((n * (n - 1) / 2 : ℤ) : ℂ)) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
      have hdC : (2 : ℂ) * (((n * (n - 1) / 2 : ℤ) : ℂ)) = (n : ℂ) * ((n : ℂ) - 1) := by
        exact_mod_cast hd
      linear_combination (1 / 2 : ℂ) * hdC
    rw [← zpow_natCast (q ^ 5), htn, ← ee_int_half n,
      show q ^ 5 = ee ((5 : ℂ) * (τ : ℂ)) from by simpa using ee_pow (τ : ℂ) 5,
      show q ^ 2 = ee ((2 : ℂ) * (τ : ℂ)) from by simpa using ee_pow (τ : ℂ) 2,
      ee_zpow, ee_zpow]
    simp only [ee, ← Complex.exp_add]
    congr 1; push_cast; rw [hdivC]; ring
  have hth4_eq : theta4 (q ^ 5) = thetaChar 0 (1 / 2) (10 * (τ : ℂ)) := by
    unfold theta4 thetaChar
    refine tsum_congr fun n ↦ ?_
    rw [← ee_int_half n, show q ^ 5 = ee ((5 : ℂ) * (τ : ℂ)) from by simpa using ee_pow (τ : ℂ) 5,
      ee_zpow]
    simp only [ee, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hS4_eq : S4 q = ee (-(1 / 5) - 4 * (τ : ℂ) / 5) *
      thetaChar (2 / 5) (1 / 2) (10 * (τ : ℂ)) := by
    unfold S4 thetaChar
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ee_int_half n, show q = ee (τ : ℂ) from rfl, ee_zpow]
    simp only [ee, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hS2_eq : S2 q = ee (-(1 / 10) - (τ : ℂ) / 5) *
      thetaChar (1 / 5) (1 / 2) (10 * (τ : ℂ)) := by
    unfold S2 thetaChar
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ee_int_half n, show q = ee (τ : ℂ) from rfl, ee_zpow]
    simp only [ee, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hJ_ne : ∀ k : ℕ, 0 < k → Jprod k q ≠ 0 := fun k hk ↦
    MockTheta.BaileyChain.qPochhammerInf_self_ne_zero (hqpow1 k hk)
  have h5a_ne : theta5a q ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 hq1)
        (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 (hqpow1 4 (by norm_num))))
      (MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq5_1)
  have h5b_ne : theta5b q ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 (hqpow1 2 (by norm_num)))
        (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 (hqpow1 3 (by norm_num))))
      (MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq5_1)
  have hG_eq : rrG q = Jprod 5 q / theta5a q := by
    rw [MockTheta.MockThetaConjectures.Hickerson.rrG_prod hq1]
    unfold Jprod theta5a
    have h5ne : qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq5_1
    have h14ne : qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
      mul_ne_zero (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 hq1)
        (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 (hqpow1 4 (by norm_num)))
    field_simp [h5ne, h14ne]
  have hH_eq : rrH q = Jprod 5 q / theta5b q := by
    rw [MockTheta.MockThetaConjectures.Hickerson.rrH_prod hq1]
    unfold Jprod theta5b
    have h5ne : qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq5_1
    have h23ne : qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
      mul_ne_zero
        (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 (hqpow1 2 (by norm_num)))
        (MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq5_1 (hqpow1 3 (by norm_num)))
    field_simp [h5ne, h23ne]
  have hpsi_eq : ∀ k : ℕ, 0 < k → psiTheta (q ^ k) = Jprod (2 * k) q ^ 2 / Jprod k q := fun k hk ↦ by
    rw [MockTheta.MockThetaConjectures.Hickerson.psiTheta_eq_J (hqpow0 k) (hqpow1 k hk)]
    simp only [Jprod, pow_one, ← pow_mul, mul_comm k 2]
  exact ⟨hJ_eq, h5a_eq, h5b_eq, hth4_eq, hS4_eq, hS2_eq, hG_eq, hH_eq, hpsi_eq, hJ_ne, h5a_ne, h5b_ne⟩

/-- **Proposition 11.4.2** (`p13:prop:four`). The four theta-product identities from the ten
fifth-order identities of `MockThetaConjectures`. -/
theorem six_products {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    f0 q + 2 * psi0 q = theta4 (q ^ 5) * rrG q + 2 * q * rrH q * S4 q ∧
    f1 q + 2 * psi1 q = theta4 (q ^ 5) * rrH q + 2 * rrG q * S2 q ∧
    -1 + F0 q + phi0 (-q) =
      -q * psiTheta (q ^ 5) * rrH (q ^ 2) + Jprod 5 q * rrG (q ^ 2) * rrH q / rrH (q ^ 2) ∧
    F1 q - q⁻¹ * phi1 (-q) =
      psiTheta (q ^ 5) * rrG (q ^ 2) + Jprod 5 q * rrG q * rrH (q ^ 2) / rrG (q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨_, hM2, hM3, hM4, hM5, _, hM7, hM8, hM9, hM10⟩ :=
    MockTheta.MockThetaConjectures.Hickerson.fifth_order_ten_identities hq0 hq1
  unfold MockTheta.MockThetaConjectures.Hickerson.M2 at hM2
  unfold MockTheta.MockThetaConjectures.Hickerson.M3 at hM3
  unfold MockTheta.MockThetaConjectures.Hickerson.M4 at hM4
  unfold MockTheta.MockThetaConjectures.Hickerson.M5 at hM5
  unfold MockTheta.MockThetaConjectures.Hickerson.M7 at hM7
  unfold MockTheta.MockThetaConjectures.Hickerson.M8 at hM8
  unfold MockTheta.MockThetaConjectures.Hickerson.M9 at hM9
  unfold MockTheta.MockThetaConjectures.Hickerson.M10 at hM10
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold S4; linear_combination hM5 + 2 * hM4
  · unfold S2; linear_combination hM10 + 2 * hM9
  · linear_combination hM2 + hM3
  · have hqmul : q * (F1 q - q⁻¹ * phi1 (-q)) =
        q * (psiTheta (q ^ 5) * rrG (q ^ 2) + Jprod 5 q * rrG q * rrH (q ^ 2) / rrG (q ^ 2)) := by
      have h1 : q * (F1 q - q⁻¹ * phi1 (-q)) = q * F1 q - phi1 (-q) := by field_simp [hqne]
      rw [h1]; linear_combination hM7 - hM8
    exact mul_left_cancel₀ hqne hqmul

/-- `A₁(τ) = q^{-1/60} (f₀(q) + 2 ψ₀(q))` (Proposition `p13:prop:monomials`). -/
noncomputable def A1 (τ : ℍ) : ℂ :=
  let q : ℂ := ee (τ : ℂ)
  ee (-(1 / 60 : ℂ) * (τ : ℂ)) * (f0 q + 2 * psi0 q)

/-- `A₂(τ) = q^{11/60} (f₁(q) + 2 ψ₁(q))` (Proposition `p13:prop:monomials`). -/
noncomputable def A2 (τ : ℍ) : ℂ :=
  let q : ℂ := ee (τ : ℂ)
  ee ((11 / 60 : ℂ) * (τ : ℂ)) * (f1 q + 2 * psi1 q)

/-- `A₃(τ) = q^{-1/120} (-1 + F₀(q) + φ₀(-q))` (Proposition `p13:prop:monomials`). -/
noncomputable def A3 (τ : ℍ) : ℂ :=
  let q : ℂ := ee (τ : ℂ)
  ee (-(1 / 120 : ℂ) * (τ : ℂ)) * (-1 + F0 q + phi0 (-q))

/-- `A₄(τ) = q^{71/120} (F₁(q) - q⁻¹ φ₁(-q))` (Proposition `p13:prop:monomials`). -/
noncomputable def A4 (τ : ℍ) : ℂ :=
  let q : ℂ := ee (τ : ℂ)
  ee ((71 / 120 : ℂ) * (τ : ℂ)) * (F1 q - q⁻¹ * phi1 (-q))

/-- Helper: non-vanishing of the three theta factors that appear with negative exponents
in the eight fifth-order monomials. -/
private lemma theta_blocks_ne_zero (τ : ℍ) :
    (∀ k : ℕ, 0 < k → thetaChar (-(1 / 6)) (1 / 2) ((3 * k : ℂ) * (τ : ℂ)) ≠ 0) ∧
    thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 ∧
    thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 := by
  obtain ⟨hJ, h5a, h5b, _, _, _, _, _, _, hJne, h5ane, h5bne⟩ := blocks τ
  refine ⟨fun k hk h0 ↦ hJne k hk ?_, fun h0 ↦ h5ane ?_, fun h0 ↦ h5bne ?_⟩
  · rw [hJ k hk, h0, mul_zero]
  · rw [h5a, h0, mul_zero]
  · rw [h5b, h0, mul_zero]

/-- **Proposition 11.4.3** (`p13:prop:monomials`). Each of `A₁, A₂, A₃, A₄` is a sum of two
constants times `ThetaMonomial`s with `N = 30` and scales dividing `30`. -/
theorem terms_are_monomials :
    ∀ F ∈ ([A1, A2, A3, A4] : List (ℍ → ℂ)),
      ∃ (c₁ c₂ : ℂ) (m₁ m₂ : ThetaMonomial),
        m₁.N = 30 ∧ m₂.N = 30 ∧
        m₁.scaleLcm ∣ 30 ∧ m₂.scaleLcm ∣ 30 ∧
        ∀ τ : ℍ, F τ = c₁ * m₁.eval τ + c₂ * m₂.eval τ := by
  have h2UHP : ∀ τ : ℍ, 0 < (2 * (τ : ℂ)).im := fun τ ↦ by
    have : (2 * (τ : ℂ)).im = 2 * (τ : ℂ).im := by simp
    have him : 0 < (τ : ℂ).im := τ.2
    rw [this]; linarith
  let dbl : ℍ → ℍ := fun τ ↦ ⟨2 * (τ : ℂ), h2UHP τ⟩
  have hnz_J5 : ∀ τ : ℍ, thetaChar ((-5 : ℤ) / (30 : ℕ)) (((15 : ℤ) / (30 : ℕ) : ℝ) : ℂ)
      ((15 : ℕ) * (τ : ℂ)) ≠ 0 := fun τ ↦ by
    have h := (theta_blocks_ne_zero τ).1 5 (by norm_num)
    convert h using 2 <;> norm_num
  have hnz_5a : ∀ τ : ℍ, thetaChar ((-9 : ℤ) / (30 : ℕ)) (((15 : ℤ) / (30 : ℕ) : ℝ) : ℂ)
      ((5 : ℕ) * (τ : ℂ)) ≠ 0 := fun τ ↦ by
    have h := (theta_blocks_ne_zero τ).2.1
    convert h using 2 <;> norm_num
  have hnz_5b : ∀ τ : ℍ, thetaChar ((-3 : ℤ) / (30 : ℕ)) (((15 : ℤ) / (30 : ℕ) : ℝ) : ℂ)
      ((5 : ℕ) * (τ : ℂ)) ≠ 0 := fun τ ↦ by
    have h := (theta_blocks_ne_zero τ).2.2
    convert h using 2 <;> norm_num
  have hnz_5a2 : ∀ τ : ℍ, thetaChar ((-9 : ℤ) / (30 : ℕ)) (((15 : ℤ) / (30 : ℕ) : ℝ) : ℂ)
      ((10 : ℕ) * (τ : ℂ)) ≠ 0 := fun τ ↦ by
    have h := (theta_blocks_ne_zero (dbl τ)).2.1
    convert h using 2
    · norm_num
    · norm_num
    · change (10 : ℂ) * (τ : ℂ) = 5 * (2 * (τ : ℂ)); ring
  have hnz_5b2 : ∀ τ : ℍ, thetaChar ((-3 : ℤ) / (30 : ℕ)) (((15 : ℤ) / (30 : ℕ) : ℝ) : ℂ)
      ((10 : ℕ) * (τ : ℂ)) ≠ 0 := fun τ ↦ by
    have h := (theta_blocks_ne_zero (dbl τ)).2.2
    convert h using 2
    · norm_num
    · norm_num
    · change (10 : ℂ) * (τ : ℂ) = 5 * (2 * (τ : ℂ)); ring
  have h30even : Even (30 : ℕ) := ⟨15, rfl⟩
  have h30pos : 0 < (30 : ℕ) := by norm_num
  -- Helper to check `Finset.univ.lcm M ∣ 30`
  have hlcm30 : ∀ {k : ℕ} (M : Fin k → ℕ), (∀ i, M i ∣ 30) → Finset.univ.lcm M ∣ 30 :=
    fun M hM ↦ Finset.lcm_dvd fun i _ ↦ hM i
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · -- Case `F = A1`
    let m₁ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 3, M := ![10, 15, 5], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![1, 1, -1], he_sum := by decide
        a := ![0, -5, -9], b := ![15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact hnz_5a τ }
    let m₂ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 3, M := ![15, 5, 10], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![1, -1, 1], he_sum := by decide
        a := ![-5, -3, 12], b := ![15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact hnz_5b τ
          · exact absurd hi (by decide) }
    refine ⟨ee (1 / 12 - 3 / 20), 2 * ee (1 / 12 - 1 / 20 - 1 / 5), m₁, m₂, rfl, rfl,
      hlcm30 ![10, 15, 5] (fun i ↦ by fin_cases i <;> decide),
      hlcm30 ![15, 5, 10] (fun i ↦ by fin_cases i <;> decide), fun τ ↦ ?_⟩
    obtain ⟨hJ, h5a, h5b, hth4, hS4, _, hG, hH, _, _, _, _⟩ := blocks τ
    have hsp := (six_products (ee_norm_pos τ) (ee_norm_lt_one τ)).1
    unfold A1; dsimp only
    rw [hsp, hG, hH, hth4, hJ 5 (by norm_num), h5a, h5b, hS4]
    have h5a_ne : thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 := (theta_blocks_ne_zero τ).2.1
    have h5b_ne : thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 := (theta_blocks_ne_zero τ).2.2
    have hval1 : m₁.eval τ =
        thetaChar 0 (1 / 2) (10 * (τ : ℂ)) *
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) *
        (thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)))⁻¹ := by
      simp only [ThetaMonomial.eval, m₁, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, zpow_one, _root_.zpow_neg_one]
      norm_num
    have hval2 : m₂.eval τ =
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) *
        (thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)))⁻¹ *
        thetaChar (2 / 5) (1 / 2) (10 * (τ : ℂ)) := by
      simp only [ThetaMonomial.eval, m₂, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, zpow_one, _root_.zpow_neg_one]
      norm_num
    rw [hval1, hval2]
    have hexp1 : ee (-(1 / 60 : ℂ) * (τ : ℂ)) *
        (ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) / ee (3 / 20 - 9 * (τ : ℂ) / 40)) =
        ee (1 / 12 - 3 / 20) := by
      simp only [ee, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
    have hexp2 : ee (-(1 / 60 : ℂ) * (τ : ℂ)) * ee (τ : ℂ) *
        (ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) / ee (1 / 20 - (τ : ℂ) / 40)) *
        ee (-(1 / 5) - 4 * (τ : ℂ) / 5) =
        ee (1 / 12 - 1 / 20 - 1 / 5) := by
      simp only [ee, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
    have he5a : ee (3 / 20 - 9 * (τ : ℂ) / 40) ≠ 0 := Complex.exp_ne_zero _
    have he5b : ee (1 / 20 - (τ : ℂ) / 40) ≠ 0 := Complex.exp_ne_zero _
    rw [← hexp1, ← hexp2]
    simp only [Nat.cast_ofNat]
    field_simp [h5a_ne, h5b_ne, he5a, he5b]
  · -- Case `F = A2`
    let m₁ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 3, M := ![10, 15, 5], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![1, 1, -1], he_sum := by decide
        a := ![0, -5, -3], b := ![15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact hnz_5b τ }
    let m₂ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 3, M := ![15, 5, 10], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![1, -1, 1], he_sum := by decide
        a := ![-5, -9, 6], b := ![15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact hnz_5a τ
          · exact absurd hi (by decide) }
    refine ⟨ee (1 / 12 - 1 / 20), 2 * ee (1 / 12 - 3 / 20 - 1 / 10), m₁, m₂, rfl, rfl,
      hlcm30 ![10, 15, 5] (fun i ↦ by fin_cases i <;> decide),
      hlcm30 ![15, 5, 10] (fun i ↦ by fin_cases i <;> decide), fun τ ↦ ?_⟩
    obtain ⟨hJ, h5a, h5b, hth4, _, hS2, hG, hH, _, _, _, _⟩ := blocks τ
    have hsp := (six_products (ee_norm_pos τ) (ee_norm_lt_one τ)).2.1
    unfold A2; dsimp only
    rw [hsp, hG, hH, hth4, hJ 5 (by norm_num), h5a, h5b, hS2]
    have h5a_ne : thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 := (theta_blocks_ne_zero τ).2.1
    have h5b_ne : thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 := (theta_blocks_ne_zero τ).2.2
    have hval1 : m₁.eval τ =
        thetaChar 0 (1 / 2) (10 * (τ : ℂ)) *
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) *
        (thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)))⁻¹ := by
      simp only [ThetaMonomial.eval, m₁, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, zpow_one, _root_.zpow_neg_one]
      norm_num
    have hval2 : m₂.eval τ =
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) *
        (thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)))⁻¹ *
        thetaChar (1 / 5) (1 / 2) (10 * (τ : ℂ)) := by
      simp only [ThetaMonomial.eval, m₂, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, zpow_one, _root_.zpow_neg_one]
      norm_num
    rw [hval1, hval2]
    have hexp1 : ee ((11 / 60 : ℂ) * (τ : ℂ)) *
        (ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) / ee (1 / 20 - (τ : ℂ) / 40)) =
        ee (1 / 12 - 1 / 20) := by
      simp only [ee, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
    have hexp2 : ee ((11 / 60 : ℂ) * (τ : ℂ)) *
        (ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) / ee (3 / 20 - 9 * (τ : ℂ) / 40)) *
        ee (-(1 / 10) - (τ : ℂ) / 5) =
        ee (1 / 12 - 3 / 20 - 1 / 10) := by
      simp only [ee, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
    have he5a : ee (3 / 20 - 9 * (τ : ℂ) / 40) ≠ 0 := Complex.exp_ne_zero _
    have he5b : ee (1 / 20 - (τ : ℂ) / 40) ≠ 0 := Complex.exp_ne_zero _
    rw [← hexp1, ← hexp2]
    simp only [Nat.cast_ofNat]
    field_simp [h5a_ne, h5b_ne, he5a, he5b]
  · -- Case `F = A3`
    let m₁ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 3, M := ![30, 15, 10], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![3, -1, -1], he_sum := by decide
        a := ![-5, -5, -3], b := ![15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact hnz_J5 τ
          · exact hnz_5b2 τ }
    let m₂ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 4, M := ![15, 10, 5, 10], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![2, 1, -1, -1], he_sum := by decide
        a := ![-5, -3, -3, -9], b := ![15, 15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact hnz_5b τ
          · exact hnz_5a2 τ }
    refine ⟨-ee (3 / 12 - 1 / 12 - 1 / 20), ee (2 / 12 + 1 / 20 - 1 / 20 - 3 / 20), m₁, m₂,
      rfl, rfl,
      hlcm30 ![30, 15, 10] (fun i ↦ by fin_cases i <;> decide),
      hlcm30 ![15, 10, 5, 10] (fun i ↦ by fin_cases i <;> decide), fun τ ↦ ?_⟩
    obtain ⟨hJ, _, h5b, _, _, _, _, hH, hpsi, hJne, _, _⟩ := blocks τ
    obtain ⟨hJ2, h5a2, h5b2, _, _, _, hG2, hH2, _, hJ2ne, _, _⟩ := blocks (dbl τ)
    have hq2 : ee ((dbl τ : ℍ) : ℂ) = ee (τ : ℂ) ^ 2 := by
      change ee (2 * (τ : ℂ)) = ee (τ : ℂ) ^ 2
      simpa using (ee_pow (τ : ℂ) 2).symm
    rw [hq2] at hJ2 h5a2 h5b2 hG2 hH2 hJ2ne
    have hJ5_q2 : Jprod 5 (ee (τ : ℂ) ^ 2) = Jprod 10 (ee (τ : ℂ)) := by
      simp [Jprod, ← pow_mul]
    rw [hJ5_q2] at hG2 hH2
    have hsp := (six_products (ee_norm_pos τ) (ee_norm_lt_one τ)).2.2.1
    unfold A3; dsimp only
    rw [hsp, hpsi 5 (by norm_num), hG2, hH, hH2]
    have hJ10ne : Jprod 10 (ee (τ : ℂ)) ≠ 0 := hJne 10 (by norm_num)
    have hJ5ne : Jprod 5 (ee (τ : ℂ)) ≠ 0 := hJne 5 (by norm_num)
    have h5b_ne : thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 := (theta_blocks_ne_zero τ).2.2
    have h5a2_ne : thetaChar (-(3 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))) ≠ 0 :=
      (theta_blocks_ne_zero (dbl τ)).2.1
    have h5b2_ne : thetaChar (-(1 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))) ≠ 0 :=
      (theta_blocks_ne_zero (dbl τ)).2.2
    have hJ5_tne : thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 :=
      (theta_blocks_ne_zero τ).1 5 (by norm_num)
    have hJ10_tne : thetaChar (-(1 / 6)) (1 / 2) ((3 * (10 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 :=
      (theta_blocks_ne_zero τ).1 10 (by norm_num)
    rw [show (2 * 5 : ℕ) = 10 by rfl, hJ 10 (by norm_num), hJ 5 (by norm_num), h5b, h5a2, h5b2]
    have hval1 : m₁.eval τ =
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (10 : ℕ) : ℂ) * (τ : ℂ)) ^ (3 : ℤ) *
        (thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)))⁻¹ *
        (thetaChar (-(1 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))))⁻¹ := by
      simp only [ThetaMonomial.eval, m₁, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        _root_.zpow_neg_one, Nat.cast_ofNat]
      have h1 : ((-5 : ℤ) : ℝ) / (30 : ℝ) = -(1 / 6 : ℝ) := by norm_num
      have h2 : (((15 : ℤ) : ℝ) / (30 : ℝ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      have h3 : ((-3 : ℤ) : ℝ) / (30 : ℝ) = -(1 / 10 : ℝ) := by norm_num
      have h4 : (30 : ℂ) * (τ : ℂ) = 3 * 10 * (τ : ℂ) := by ring
      have h5 : (15 : ℂ) * (τ : ℂ) = 3 * 5 * (τ : ℂ) := by ring
      have h6 : (10 : ℂ) * (τ : ℂ) = 5 * (2 * (τ : ℂ)) := by ring
      rw [h1, h2, h3, h4, h5, h6]; norm_num
    have hval2 : m₂.eval τ =
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) ^ (2 : ℤ) *
        thetaChar (-(1 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))) *
        (thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ)))⁻¹ *
        (thetaChar (-(3 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))))⁻¹ := by
      simp only [ThetaMonomial.eval, m₂, Fin.prod_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, zpow_one, _root_.zpow_neg_one, Nat.cast_ofNat]
      have h1 : ((-5 : ℤ) : ℝ) / (30 : ℝ) = -(1 / 6 : ℝ) := by norm_num
      have h2 : (((15 : ℤ) : ℝ) / (30 : ℝ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      have h3 : ((-3 : ℤ) : ℝ) / (30 : ℝ) = -(1 / 10 : ℝ) := by norm_num
      have h4 : ((-9 : ℤ) : ℝ) / (30 : ℝ) = -(3 / 10 : ℝ) := by norm_num
      have h5 : (15 : ℂ) * (τ : ℂ) = 3 * 5 * (τ : ℂ) := by ring
      have h6 : (10 : ℂ) * (τ : ℂ) = 5 * (2 * (τ : ℂ)) := by ring
      rw [h1, h2, h3, h4, h5, h6]; norm_num
    rw [hval1, hval2]
    have hexp1 : ee (-(1 / 120 : ℂ) * (τ : ℂ)) * ee (τ : ℂ) *
        ee (1 / 12 - (10 : ℂ) * (τ : ℂ) / 24) ^ 3 /
        (ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) * ee (1 / 20 - (2 * (τ : ℂ)) / 40)) =
        ee (3 / 12 - 1 / 12 - 1 / 20) := by
      simp only [ee, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
    have hexp2 : ee (-(1 / 120 : ℂ) * (τ : ℂ)) *
        ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) ^ 2 * ee (1 / 20 - (2 * (τ : ℂ)) / 40) /
        (ee (1 / 20 - (τ : ℂ) / 40) * ee (3 / 20 - 9 * (2 * (τ : ℂ)) / 40)) =
        ee (2 / 12 + 1 / 20 - 1 / 20 - 3 / 20) := by
      simp only [ee, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
    have he1 : ee (1 / 12 - (10 : ℂ) * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have he2 : ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have he3 : ee (1 / 20 - (2 * (τ : ℂ)) / 40) ≠ 0 := Complex.exp_ne_zero _
    have he4 : ee (1 / 20 - (τ : ℂ) / 40) ≠ 0 := Complex.exp_ne_zero _
    have he5 : ee (3 / 20 - 9 * (2 * (τ : ℂ)) / 40) ≠ 0 := Complex.exp_ne_zero _
    simp only [dbl, zpow_ofNat, Nat.cast_ofNat] at hJ10_tne hJ5_tne ⊢
    rw [← hexp1, ← hexp2]
    set X1 := ee (1 / 12 - (10 : ℂ) * (τ : ℂ) / 24)
    set X2 := ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24)
    set X3 := ee (1 / 20 - (2 * (τ : ℂ)) / 40)
    set X4 := ee (1 / 20 - (τ : ℂ) / 40)
    set X5 := ee (3 / 20 - 9 * (2 * (τ : ℂ)) / 40)
    set Y1 := thetaChar (-(1 / 6)) (1 / 2) ((3 * 10 : ℂ) * (τ : ℂ))
    set Y2 := thetaChar (-(1 / 6)) (1 / 2) ((3 * 5 : ℂ) * (τ : ℂ))
    set Y3 := thetaChar (-(1 / 10)) (1 / 2) (5 * (2 * (τ : ℂ)))
    set Y4 := thetaChar (-(1 / 10)) (1 / 2) (5 * (τ : ℂ))
    set Y5 := thetaChar (-(3 / 10)) (1 / 2) (5 * (2 * (τ : ℂ)))
    field_simp [he1, he2, he3, he4, he5, hJ10_tne, hJ5_tne, h5b2_ne, h5b_ne, h5a2_ne]
  · -- Case `F = A4`
    let m₁ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 3, M := ![30, 15, 10], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![3, -1, -1], he_sum := by decide
        a := ![-5, -5, -9], b := ![15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact hnz_J5 τ
          · exact hnz_5a2 τ }
    let m₂ : ThetaMonomial :=
      { N := 30, hN_pos := h30pos, hN_even := h30even
        k := 4, M := ![15, 10, 5, 10], hM_pos := fun i ↦ by fin_cases i <;> decide
        e := ![2, 1, -1, -1], he_sum := by decide
        a := ![-5, -9, -9, -3], b := ![15, 15, 15, 15]
        h_nonzero := fun i hi τ ↦ by
          fin_cases i
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact hnz_5a τ
          · exact hnz_5b2 τ }
    refine ⟨ee (3 / 12 - 1 / 12 - 3 / 20), ee (2 / 12 + 3 / 20 - 3 / 20 - 1 / 20), m₁, m₂,
      rfl, rfl,
      hlcm30 ![30, 15, 10] (fun i ↦ by fin_cases i <;> decide),
      hlcm30 ![15, 10, 5, 10] (fun i ↦ by fin_cases i <;> decide), fun τ ↦ ?_⟩
    obtain ⟨hJ, h5a, _, _, _, _, hG, _, hpsi, hJne, _, _⟩ := blocks τ
    obtain ⟨hJ2, h5a2, h5b2, _, _, _, hG2, hH2, _, hJ2ne, _, _⟩ := blocks (dbl τ)
    have hq2 : ee ((dbl τ : ℍ) : ℂ) = ee (τ : ℂ) ^ 2 := by
      change ee (2 * (τ : ℂ)) = ee (τ : ℂ) ^ 2
      simpa using (ee_pow (τ : ℂ) 2).symm
    rw [hq2] at hJ2 h5a2 h5b2 hG2 hH2 hJ2ne
    have hJ5_q2 : Jprod 5 (ee (τ : ℂ) ^ 2) = Jprod 10 (ee (τ : ℂ)) := by
      simp [Jprod, ← pow_mul]
    rw [hJ5_q2] at hG2 hH2
    have hsp := (six_products (ee_norm_pos τ) (ee_norm_lt_one τ)).2.2.2
    unfold A4; dsimp only
    rw [hsp, hpsi 5 (by norm_num), hG, hG2, hH2]
    have h5a_ne : thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)) ≠ 0 := (theta_blocks_ne_zero τ).2.1
    have h5a2_ne : thetaChar (-(3 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))) ≠ 0 :=
      (theta_blocks_ne_zero (dbl τ)).2.1
    have h5b2_ne : thetaChar (-(1 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))) ≠ 0 :=
      (theta_blocks_ne_zero (dbl τ)).2.2
    have hJ5_tne : thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 :=
      (theta_blocks_ne_zero τ).1 5 (by norm_num)
    have hJ10_tne : thetaChar (-(1 / 6)) (1 / 2) ((3 * (10 : ℕ) : ℂ) * (τ : ℂ)) ≠ 0 :=
      (theta_blocks_ne_zero τ).1 10 (by norm_num)
    rw [show (2 * 5 : ℕ) = 10 by rfl, hJ 10 (by norm_num), hJ 5 (by norm_num), h5a, h5a2, h5b2]
    have hval1 : m₁.eval τ =
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (10 : ℕ) : ℂ) * (τ : ℂ)) ^ (3 : ℤ) *
        (thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)))⁻¹ *
        (thetaChar (-(3 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))))⁻¹ := by
      simp only [ThetaMonomial.eval, m₁, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        _root_.zpow_neg_one, Nat.cast_ofNat]
      have h1 : ((-5 : ℤ) : ℝ) / (30 : ℝ) = -(1 / 6 : ℝ) := by norm_num
      have h2 : (((15 : ℤ) : ℝ) / (30 : ℝ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      have h3 : ((-9 : ℤ) : ℝ) / (30 : ℝ) = -(3 / 10 : ℝ) := by norm_num
      have h4 : (30 : ℂ) * (τ : ℂ) = 3 * 10 * (τ : ℂ) := by ring
      have h5 : (15 : ℂ) * (τ : ℂ) = 3 * 5 * (τ : ℂ) := by ring
      have h6 : (10 : ℂ) * (τ : ℂ) = 5 * (2 * (τ : ℂ)) := by ring
      rw [h1, h2, h3, h4, h5, h6]; norm_num
    have hval2 : m₂.eval τ =
        thetaChar (-(1 / 6)) (1 / 2) ((3 * (5 : ℕ) : ℂ) * (τ : ℂ)) ^ (2 : ℤ) *
        thetaChar (-(3 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))) *
        (thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ)))⁻¹ *
        (thetaChar (-(1 / 10)) (1 / 2) (5 * (2 * (τ : ℂ))))⁻¹ := by
      simp only [ThetaMonomial.eval, m₂, Fin.prod_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, zpow_one, _root_.zpow_neg_one, Nat.cast_ofNat]
      have h1 : ((-5 : ℤ) : ℝ) / (30 : ℝ) = -(1 / 6 : ℝ) := by norm_num
      have h2 : (((15 : ℤ) : ℝ) / (30 : ℝ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      have h3 : ((-3 : ℤ) : ℝ) / (30 : ℝ) = -(1 / 10 : ℝ) := by norm_num
      have h4 : ((-9 : ℤ) : ℝ) / (30 : ℝ) = -(3 / 10 : ℝ) := by norm_num
      have h5 : (15 : ℂ) * (τ : ℂ) = 3 * 5 * (τ : ℂ) := by ring
      have h6 : (10 : ℂ) * (τ : ℂ) = 5 * (2 * (τ : ℂ)) := by ring
      rw [h1, h2, h3, h4, h5, h6]; norm_num
    rw [hval1, hval2]
    have hexp1 : ee ((71 / 120 : ℂ) * (τ : ℂ)) *
        ee (1 / 12 - (10 : ℂ) * (τ : ℂ) / 24) ^ 3 /
        (ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) * ee (3 / 20 - 9 * (2 * (τ : ℂ)) / 40)) =
        ee (3 / 12 - 1 / 12 - 3 / 20) := by
      simp only [ee, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
    have hexp2 : ee ((71 / 120 : ℂ) * (τ : ℂ)) *
        ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) ^ 2 * ee (3 / 20 - 9 * (2 * (τ : ℂ)) / 40) /
        (ee (3 / 20 - 9 * (τ : ℂ) / 40) * ee (1 / 20 - (2 * (τ : ℂ)) / 40)) =
        ee (2 / 12 + 3 / 20 - 3 / 20 - 1 / 20) := by
      simp only [ee, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
    have he1 : ee (1 / 12 - (10 : ℂ) * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have he2 : ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have he3 : ee (3 / 20 - 9 * (2 * (τ : ℂ)) / 40) ≠ 0 := Complex.exp_ne_zero _
    have he4 : ee (3 / 20 - 9 * (τ : ℂ) / 40) ≠ 0 := Complex.exp_ne_zero _
    have he5 : ee (1 / 20 - (2 * (τ : ℂ)) / 40) ≠ 0 := Complex.exp_ne_zero _
    simp only [dbl, zpow_ofNat, Nat.cast_ofNat] at hJ10_tne hJ5_tne ⊢
    rw [← hexp1, ← hexp2]
    set X1 := ee (1 / 12 - (10 : ℂ) * (τ : ℂ) / 24)
    set X2 := ee (1 / 12 - (5 : ℂ) * (τ : ℂ) / 24)
    set X3 := ee (3 / 20 - 9 * (2 * (τ : ℂ)) / 40)
    set X4 := ee (3 / 20 - 9 * (τ : ℂ) / 40)
    set X5 := ee (1 / 20 - (2 * (τ : ℂ)) / 40)
    set Y1 := thetaChar (-(1 / 6)) (1 / 2) ((3 * 10 : ℂ) * (τ : ℂ))
    set Y2 := thetaChar (-(1 / 6)) (1 / 2) ((3 * 5 : ℂ) * (τ : ℂ))
    set Y3 := thetaChar (-(3 / 10)) (1 / 2) (5 * (2 * (τ : ℂ)))
    set Y4 := thetaChar (-(3 / 10)) (1 / 2) (5 * (τ : ℂ))
    set Y5 := thetaChar (-(1 / 10)) (1 / 2) (5 * (2 * (τ : ℂ)))
    field_simp [he1, he2, he3, he4, he5, hJ10_tne, hJ5_tne, h5a2_ne, h5a_ne, h5b2_ne]

/-! ### Section 11.5: The six components, independence, `R(γ)`, and finiteness of `⟨T, S⟩` -/

/-- **Definition 11.5.1** (`p13:def:Cj`). The six components `C₁, …, C₆` of `F₅ = F_{5,1} + F_{5,2}`
from `FifthOrder`, regarded as functions on `ℍ`. -/
noncomputable def component (j : Fin 6) (τ : ℍ) : ℂ :=
  MockTheta.FifthOrder.Fifth.F5 (τ : ℂ) j

/-- Helper: explicit formulas for each component `F5 τ j` (`j : Fin 6`). -/
private lemma F5_eval_0 (τ : ℂ) :
    MockTheta.FifthOrder.Fifth.F5 τ 0 =
      cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * f0 (cexp (2 * π * I * τ)) +
      2 * cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * psi0 (cexp (2 * π * I * τ)) := rfl

private lemma F5_eval_1 (τ : ℂ) :
    MockTheta.FifthOrder.Fifth.F5 τ 1 =
      cexp (2 * π * I * (11 / 60 : ℂ) * τ) * f1 (cexp (2 * π * I * τ)) +
      2 * cexp (2 * π * I * (11 / 60 : ℂ) * τ) * psi1 (cexp (2 * π * I * τ)) := rfl

private lemma F5_eval_2 (τ : ℂ) :
    MockTheta.FifthOrder.Fifth.F5 τ 2 =
      cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * (-1 + F0 (cexp (π * I * τ))) +
      cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * phi0 (-cexp (π * I * τ)) := rfl

private lemma F5_eval_3 (τ : ℂ) :
    MockTheta.FifthOrder.Fifth.F5 τ 3 =
      cexp (2 * π * I * (71 / 240 : ℂ) * τ) * F1 (cexp (π * I * τ)) +
      (-cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * phi1 (-cexp (π * I * τ))) := rfl

private lemma F5_eval_4 (τ : ℂ) :
    MockTheta.FifthOrder.Fifth.F5 τ 4 =
      cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * (-1 + F0 (-cexp (π * I * τ))) +
      cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * phi0 (cexp (π * I * τ)) := rfl

private lemma F5_eval_5 (τ : ℂ) :
    MockTheta.FifthOrder.Fifth.F5 τ 5 =
      cexp (2 * π * I * (71 / 240 : ℂ) * τ) * F1 (-cexp (π * I * τ)) +
      cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * phi1 (cexp (π * I * τ)) := rfl

/-- Equation `(p13:eq:CfromA)` of Definition `11.5.1`: expressing `C₁, …, C₆` in terms of
`A₁, …, A₄`. -/
theorem component_eq_A (τ : ℍ) :
    component 0 τ = A1 τ ∧
    component 1 τ = A2 τ ∧
    component 2 τ = A3 (halfUHP τ) ∧
    component 3 τ = A4 (halfUHP τ) ∧
    component 4 τ = ee (1 / 240) * A3 (halfAddOneUHP τ) ∧
    component 5 τ = ee (-(71 / 240)) * A4 (halfAddOneUHP τ) := by
  have hp_half : ee ((halfUHP τ : ℍ) : ℂ) = cexp (π * I * (τ : ℂ)) := by
    change cexp (2 * π * I * ((τ : ℂ) / 2)) = _
    congr 1; ring
  have hp_half1 : ee ((halfAddOneUHP τ : ℍ) : ℂ) = -cexp (π * I * (τ : ℂ)) := by
    change cexp (2 * π * I * (((τ : ℂ) + 1) / 2)) = _
    rw [show 2 * π * I * (((τ : ℂ) + 1) / 2) = π * I * (τ : ℂ) + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have h49 : cexp (2 * π * I * (-49 / 240 : ℂ) * (τ : ℂ)) =
      cexp (2 * π * I * (71 / 240 : ℂ) * (τ : ℂ)) * (cexp (π * I * (τ : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold component A1 ee; dsimp only; rw [F5_eval_0]
    have h1 : 2 * π * I * (-1 / 60 : ℂ) * (τ : ℂ) = 2 * π * I * (-(1 / 60 : ℂ) * (τ : ℂ)) := by ring
    rw [h1]; ring
  · unfold component A2 ee; dsimp only; rw [F5_eval_1]
    have h1 : 2 * π * I * (11 / 60 : ℂ) * (τ : ℂ) = 2 * π * I * ((11 / 60 : ℂ) * (τ : ℂ)) := by ring
    rw [h1]; ring
  · unfold component A3; dsimp only; rw [F5_eval_2, hp_half]
    have h1 : ee (-(1 / 120 : ℂ) * ((halfUHP τ : ℍ) : ℂ)) =
        cexp (2 * π * I * (-1 / 240 : ℂ) * (τ : ℂ)) := by
      change cexp (2 * π * I * (-(1 / 120 : ℂ) * ((τ : ℂ) / 2))) = _
      congr 1; ring
    rw [h1]; ring
  · unfold component A4; dsimp only; rw [F5_eval_3, hp_half]
    have h1 : ee ((71 / 120 : ℂ) * ((halfUHP τ : ℍ) : ℂ)) =
        cexp (2 * π * I * (71 / 240 : ℂ) * (τ : ℂ)) := by
      change cexp (2 * π * I * ((71 / 120 : ℂ) * ((τ : ℂ) / 2))) = _
      congr 1; ring
    rw [h1, h49]; ring
  · unfold component A3; dsimp only; rw [F5_eval_4, hp_half1, neg_neg]
    have h1 : ee (1 / 240) * ee (-(1 / 120 : ℂ) * ((halfAddOneUHP τ : ℍ) : ℂ)) =
        cexp (2 * π * I * (-1 / 240 : ℂ) * (τ : ℂ)) := by
      change cexp (2 * π * I * (1 / 240 : ℂ)) *
          cexp (2 * π * I * (-(1 / 120 : ℂ) * (((τ : ℂ) + 1) / 2))) = _
      rw [← Complex.exp_add]; congr 1; ring
    rw [← mul_assoc, h1]; ring
  · unfold component A4; dsimp only; rw [F5_eval_5, hp_half1, neg_neg, inv_neg]
    have h1 : ee (-(71 / 240)) * ee ((71 / 120 : ℂ) * ((halfAddOneUHP τ : ℍ) : ℂ)) =
        cexp (2 * π * I * (71 / 240 : ℂ) * (τ : ℂ)) := by
      change cexp (2 * π * I * (-(71 / 240 : ℂ))) *
          cexp (2 * π * I * ((71 / 120 : ℂ) * (((τ : ℂ) + 1) / 2))) = _
      rw [← Complex.exp_add]; congr 1; ring
    rw [← mul_assoc, h1, h49]; ring

/-- **Theorem 11.5.3** (`p13:thm:fin`). Each of the six components `C₁, …, C₆` is modular of
weight `1/2`, with a multiplier of finite image, on a finite-index subgroup of `SL(2, ℤ)`. -/
theorem six_forms_finite_index (j : Fin 6) :
    ∃ (Γ : Subgroup SL(2, ℤ)) (ε : Γ → ℂˣ),
      Γ.FiniteIndex ∧
      (Set.range ε).Finite ∧
      ∀ (γ : Γ) (τ : ℍ), slashHalf (component j) γ.1 τ = (ε γ : ℂ) * component j τ := by
  have hA_mod : ∀ F ∈ ([A1, A2, A3, A4] : List (ℍ → ℂ)),
      ∃ (Γ : Subgroup SL(2, ℤ)) (ε : Γ → ℂˣ),
        Γ.FiniteIndex ∧
        (Set.range ε).Finite ∧
        ∀ (γ : Γ) (τ : ℍ), slashHalf F γ.1 τ = (ε γ : ℂ) * F τ := by
    intro F hF
    obtain ⟨c₁, c₂, m₁, m₂, _, _, _, _, hFeq⟩ := terms_are_monomials F hF
    let cs : Fin 2 → ℂ := ![c₁, c₂]
    let ms : Fin 2 → ThetaMonomial := ![m₁, m₂]
    obtain ⟨Γ, ε, hfi, hfin, hmod⟩ := sum_modular ms cs
    have hF_sum : F = fun τ ↦ ∑ i : Fin 2, cs i * (ms i).eval τ := by
      ext τ; simp [cs, ms, Fin.sum_univ_two, hFeq τ]
    rw [hF_sum]
    exact ⟨Γ, ε, hfi, hfin, hmod⟩
  have hT_half : ∀ (A : ℍ → ℂ) (τ : ℍ),
      slashHalf (fun w ↦ A (halfUHP w)) ModularGroup.T τ = A (halfAddOneUHP τ) := by
    intro A τ
    unfold slashHalf; dsimp only
    have hT00 : ModularGroup.T 0 0 = 1 := rfl
    have hT01 : ModularGroup.T 0 1 = 1 := rfl
    have hT10 : ModularGroup.T 1 0 = 0 := rfl
    have hT11 : ModularGroup.T 1 1 = 1 := rfl
    have hact : halfUHP (ModularGroup.T • τ) = halfAddOneUHP τ := by
      ext
      change ((ModularGroup.T • τ : ℍ) : ℂ) / 2 = ((τ : ℂ) + 1) / 2
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, hT00, hT01, hT10, hT11]; simp
    have hsq1 : sqrtBranch (1 : ℂ) = 1 :=
      MockTheta.LerchSums.sqrtBranch_eq_of_sq (by norm_num) (by norm_num)
    rw [hT10, hT11, hact]; simp [hsq1]
  match j with
  | 0 =>
    obtain ⟨Γ, ε, hfi, hfin, hmod⟩ := hA_mod A1 (by simp)
    have hC : component 0 = A1 := funext fun τ ↦ (component_eq_A τ).1
    rw [hC]; exact ⟨Γ, ε, hfi, hfin, hmod⟩
  | 1 =>
    obtain ⟨Γ, ε, hfi, hfin, hmod⟩ := hA_mod A2 (by simp)
    have hC : component 1 = A2 := funext fun τ ↦ (component_eq_A τ).2.1
    rw [hC]; exact ⟨Γ, ε, hfi, hfin, hmod⟩
  | 2 =>
    obtain ⟨ΓA, εA, hfiA, hfinA, hmodA⟩ := hA_mod A3 (by simp)
    haveI : ΓA.FiniteIndex := hfiA
    obtain ⟨ΓB, εB, hfiB, hfinB, _, hmodB, _⟩ := slash_half_variable A3 ΓA εA hfinA hmodA
    have hC : component 2 = fun τ ↦ A3 (halfUHP τ) := funext fun τ ↦ (component_eq_A τ).2.2.1
    rw [hC]; exact ⟨ΓB, εB, hfiB, hfinB, hmodB⟩
  | 3 =>
    obtain ⟨ΓA, εA, hfiA, hfinA, hmodA⟩ := hA_mod A4 (by simp)
    haveI : ΓA.FiniteIndex := hfiA
    obtain ⟨ΓB, εB, hfiB, hfinB, _, hmodB, _⟩ := slash_half_variable A4 ΓA εA hfinA hmodA
    have hC : component 3 = fun τ ↦ A4 (halfUHP τ) := funext fun τ ↦ (component_eq_A τ).2.2.2.1
    rw [hC]; exact ⟨ΓB, εB, hfiB, hfinB, hmodB⟩
  | 4 =>
    obtain ⟨ΓA, εA, hfiA, hfinA, hmodA⟩ := hA_mod A3 (by simp)
    haveI : ΓA.FiniteIndex := hfiA
    obtain ⟨_, _, _, _, _, _, ΓBT, εBT, hfiBT, hfinBT, _, hmodBT⟩ :=
      slash_half_variable A3 ΓA εA hfinA hmodA
    have hC : component 4 = fun τ ↦ ee (1 / 240) *
        slashHalf (fun w ↦ A3 (halfUHP w)) ModularGroup.T τ := by
      ext τ; rw [(component_eq_A τ).2.2.2.2.1, hT_half]
    refine ⟨ΓBT, εBT, hfiBT, hfinBT, fun γ τ ↦ ?_⟩
    rw [hC]
    have hlin : slashHalf (fun w ↦ ee (1 / 240) *
        slashHalf (fun u ↦ A3 (halfUHP u)) ModularGroup.T w) γ.1 τ =
        ee (1 / 240) * slashHalf (slashHalf (fun u ↦ A3 (halfUHP u)) ModularGroup.T) γ.1 τ := by
      unfold slashHalf; ring
    rw [hlin, hmodBT γ τ]; ring
  | 5 =>
    obtain ⟨ΓA, εA, hfiA, hfinA, hmodA⟩ := hA_mod A4 (by simp)
    haveI : ΓA.FiniteIndex := hfiA
    obtain ⟨_, _, _, _, _, _, ΓBT, εBT, hfiBT, hfinBT, _, hmodBT⟩ :=
      slash_half_variable A4 ΓA εA hfinA hmodA
    have hC : component 5 = fun τ ↦ ee (-(71 / 240)) *
        slashHalf (fun w ↦ A4 (halfUHP w)) ModularGroup.T τ := by
      ext τ; rw [(component_eq_A τ).2.2.2.2.2, hT_half]
    refine ⟨ΓBT, εBT, hfiBT, hfinBT, fun γ τ ↦ ?_⟩
    rw [hC]
    have hlin : slashHalf (fun w ↦ ee (-(71 / 240)) *
        slashHalf (fun u ↦ A4 (halfUHP u)) ModularGroup.T w) γ.1 τ =
        ee (-(71 / 240)) * slashHalf (slashHalf (fun u ↦ A4 (halfUHP u)) ModularGroup.T) γ.1 τ := by
      unfold slashHalf; ring
    rw [hlin, hmodBT γ τ]; ring

/-- Helper: Bernoulli lower bound for finite products `∏_{j<k} (1 - a_j) ≥ 1 - ∑_{j<k} a_j`. -/
private lemma prod_one_sub_ge_one_sub_sum {k : ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    1 - ∑ j ∈ Finset.range k, a j ≤ ∏ j ∈ Finset.range k, (1 - a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - a k := by linarith [ha1 k]
    have h2 := mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (∑ j ∈ Finset.range k, a j) * a k :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ ha0 j) (ha0 k)
    nlinarith

/-- Helper: for real `r` with `|r| ≤ 1/4`, `‖qPochhammer r (r^2) k‖ ≥ 1/2` and `≤ 3`. -/
private lemma qPochhammer_real_bounds {r : ℝ} (hr : |r| ≤ 1 / 4) (k : ℕ) :
    (1 / 2 : ℝ) ≤ ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) k‖ ∧
    ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) k‖ ≤ 3 := by
  set s : ℝ := |r|
  have hs0 : 0 ≤ s := abs_nonneg r
  have hs4 : s ≤ 1 / 4 := hr
  have hlow_prod : ∀ n : ℕ, ∏ j ∈ Finset.range n, (1 - s ^ (2 * j + 1)) ≤
      ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) n‖ := fun n ↦ by
    induction n with
    | zero => simp [MockTheta.BaileyChain.qPochhammer]
    | succ m ih =>
      rw [Finset.prod_range_succ, MockTheta.BaileyChain.qPochhammer_succ_right, norm_mul]
      have hfac : 1 - s ^ (2 * m + 1) ≤ ‖(1 : ℂ) - (r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ := by
        have hnr : ‖(r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ = s ^ (2 * m + 1) := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, ← pow_succ']
        have htri : 1 - ‖(r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ ≤ ‖(1 : ℂ) - (r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ := by
          simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) ((r : ℂ) * ((r : ℂ) ^ 2) ^ m)
        linarith
      have hpos : 0 ≤ 1 - s ^ (2 * m + 1) := by
        have : s ^ (2 * m + 1) ≤ 1 / 4 :=
          (pow_le_pow_of_le_one hs0 (by linarith) (by omega : 1 ≤ 2 * m + 1)).trans (by simpa using hs4)
        linarith
      exact mul_le_mul ih hfac hpos (norm_nonneg _)
  have hupp_prod : ∀ n : ℕ, ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) n‖ ≤
      Real.exp (∑ j ∈ Finset.range n, s ^ (2 * j + 1)) := fun n ↦ by
    induction n with
    | zero => simp [MockTheta.BaileyChain.qPochhammer]
    | succ m ih =>
      rw [MockTheta.BaileyChain.qPochhammer_succ_right, norm_mul, Finset.sum_range_succ, Real.exp_add]
      have hfac : ‖(1 : ℂ) - (r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ ≤ Real.exp (s ^ (2 * m + 1)) := by
        have hnr : ‖(r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ = s ^ (2 * m + 1) := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, ← pow_succ']
        have htri : ‖(1 : ℂ) - (r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ ≤ 1 + s ^ (2 * m + 1) := by
          calc
            ‖(1 : ℂ) - (r : ℂ) * ((r : ℂ) ^ 2) ^ m‖
                ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * ((r : ℂ) ^ 2) ^ m‖ := norm_sub_le _ _
            _ = 1 + s ^ (2 * m + 1) := by rw [norm_one, hnr]
        linarith [Real.add_one_le_exp (s ^ (2 * m + 1))]
      exact mul_le_mul ih hfac (norm_nonneg _) (Real.exp_pos _).le
  have hsum_le : ∑ j ∈ Finset.range k, s ^ (2 * j + 1) ≤ 1 / 2 := by
    have hterm : ∀ j, s ^ (2 * j + 1) ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := fun j ↦ by
      rw [pow_succ']
      have h1 : s ^ (2 * j) ≤ (1 / 4 : ℝ) ^ j := by
        calc
          s ^ (2 * j) ≤ (1 / 4 : ℝ) ^ (2 * j) := pow_le_pow_left₀ hs0 hs4 _
          _ ≤ (1 / 4 : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact mul_le_mul hs4 h1 (pow_nonneg hs0 _) (by norm_num)
    have h1 : ∑ j ∈ Finset.range k, s ^ (2 * j + 1) ≤
        ∑ j ∈ Finset.range k, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)] at h1
    have hsimp : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1)) =
        (1 - (1 / 4 : ℝ) ^ k) / 3 := by ring
    have hpow0 : 0 ≤ (1 / 4 : ℝ) ^ k := pow_nonneg (by norm_num) k
    linarith
  have hlow : 1 / 2 ≤ ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) k‖ := by
    have hbern := prod_one_sub_ge_one_sub_sum (k := k) (a := fun j ↦ s ^ (2 * j + 1))
      (fun j ↦ pow_nonneg hs0 _)
      (fun j ↦ (pow_le_pow_of_le_one hs0 (by linarith) (by omega : 1 ≤ 2 * j + 1)).trans (by linarith))
    linarith [hlow_prod k]
  have hupp : ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) k‖ ≤ 3 := by
    calc
      ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) k‖
          ≤ Real.exp (1 / 2) := (hupp_prod k).trans (Real.exp_le_exp.mpr hsum_le)
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  exact ⟨hlow, hupp⟩

private lemma F0_est {r : ℝ} (hr : |r| ≤ 1 / 4) : ‖F0 (r : ℂ) - 1‖ ≤ 4 * |r| ^ 2 := by
  set s : ℝ := |r|
  have hs0 : 0 ≤ s := abs_nonneg r
  have hr1 : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hhasSum := MockTheta.FifthOrder.Fifth.hasSum.1
  have hs_summ : Summable (fun n : ℕ ↦ (r : ℂ) ^ (2 * n ^ 2) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) n) :=
    (hhasSum (r : ℂ) hr1).2.2.1.of_norm
  unfold F0
  rw [hs_summ.tsum_eq_zero_add]
  simp only [zero_pow two_ne_zero, mul_zero, pow_zero, MockTheta.BaileyChain.qPochhammer_zero,
    div_one, add_sub_cancel_left]
  have htail_summ : Summable (fun m : ℕ ↦ (2 * s ^ 2) * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : ∀ m : ℕ, ‖(r : ℂ) ^ (2 * (m + 1) ^ 2) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1)‖ ≤
      (2 * s ^ 2) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hden := (qPochhammer_real_bounds hr (m + 1)).1
    have hnum : s ^ (2 * (m + 1) ^ 2) ≤ s ^ 2 * (1 / 4 : ℝ) ^ m := by
      have hexp : 2 + m ≤ 2 * (m + 1) ^ 2 := by nlinarith
      calc
        s ^ (2 * (m + 1) ^ 2) ≤ s ^ (2 + m) := pow_le_pow_of_le_one hs0 (by linarith) hexp
        _ = s ^ 2 * s ^ m := pow_add s 2 m
        _ ≤ s ^ 2 * (1 / 4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hr m) (sq_nonneg s)
    rw [div_le_iff₀ (by linarith)]
    change s ^ (2 * (m + 1) ^ 2) ≤ _
    have hpos : 0 ≤ s ^ 2 * (1 / 4 : ℝ) ^ m := by positivity
    nlinarith
  have hnorm_le := norm_tsum_le_tsum_norm ((hhasSum (r : ℂ) hr1).2.2.1.comp_injective Nat.succ_injective)
  have hsum_le : ∑' m : ℕ, ‖(r : ℂ) ^ (2 * (m + 1) ^ 2) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1)‖ ≤
      ∑' m : ℕ, (2 * s ^ 2) * (1 / 4 : ℝ) ^ m :=
    Summable.tsum_le_tsum hbound ((hhasSum (r : ℂ) hr1).2.2.1.comp_injective Nat.succ_injective)
      htail_summ
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_le
  linarith [hnorm_le.trans hsum_le, sq_nonneg s]

private lemma phi0_est {r : ℝ} (hr : |r| ≤ 1 / 4) :
    ‖phi0 (r : ℂ) - (1 + (r : ℂ))‖ ≤ 5 * |r| ^ 2 := by
  set s : ℝ := |r|
  have hs0 : 0 ≤ s := abs_nonneg r
  have hr1 : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hhasSum := MockTheta.FifthOrder.Fifth.hasSum.1
  have hs_summ : Summable (fun n : ℕ ↦ (r : ℂ) ^ (n ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) n) :=
    (hhasSum (r : ℂ) hr1).2.2.2.2.2.2.1.of_norm
  unfold phi0
  have hs_summ1 : Summable (fun b : ℕ ↦ (r : ℂ) ^ ((b + 1) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (b + 1)) :=
    hs_summ.comp_injective Nat.succ_injective
  rw [hs_summ.tsum_eq_zero_add, hs_summ1.tsum_eq_zero_add]
  have h0term : (r : ℂ) ^ (0 ^ 2) * MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) 0 = 1 := by
    simp [MockTheta.BaileyChain.qPochhammer]
  have h1term : (r : ℂ) ^ (1 ^ 2) * MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) 1 =
      (r : ℂ) + (r : ℂ) ^ 2 := by
    simp [MockTheta.BaileyChain.qPochhammer]; ring
  rw [h0term, h1term]
  have hsub : 1 + ((r : ℂ) + (r : ℂ) ^ 2 + ∑' m : ℕ, (r : ℂ) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2)) - (1 + (r : ℂ)) =
      (r : ℂ) ^ 2 + ∑' m : ℕ, (r : ℂ) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2) := by ring
  rw [hsub]
  have htail_summ : Summable (fun m : ℕ ↦ (3 * s ^ 2) * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnr : |-r| ≤ 1 / 4 := by rwa [abs_neg]
  have hbound : ∀ m : ℕ, ‖(r : ℂ) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2)‖ ≤
      (3 * s ^ 2) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hupp : ‖MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2)‖ ≤ 3 := by
      have h := (qPochhammer_real_bounds hnr (m + 2)).2
      simpa [Complex.ofReal_neg, neg_sq] using h
    have hnum : s ^ ((m + 2) ^ 2) ≤ s ^ 2 * (1 / 4 : ℝ) ^ m := by
      have hexp : 2 + m ≤ (m + 2) ^ 2 := by nlinarith
      calc
        s ^ ((m + 2) ^ 2) ≤ s ^ (2 + m) := pow_le_pow_of_le_one hs0 (by linarith) hexp
        _ = s ^ 2 * s ^ m := pow_add s 2 m
        _ ≤ s ^ 2 * (1 / 4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hr m) (sq_nonneg s)
    calc
      s ^ ((m + 2) ^ 2) * ‖MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2)‖
          ≤ (s ^ 2 * (1 / 4 : ℝ) ^ m) * 3 := mul_le_mul hnum hupp (norm_nonneg _) (by positivity)
      _ = (3 * s ^ 2) * (1 / 4 : ℝ) ^ m := by ring
  have hts_norm : Summable (fun m : ℕ ↦ ‖(r : ℂ) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2)‖) :=
    (hhasSum (r : ℂ) hr1).2.2.2.2.2.2.1.comp_injective (fun _ _ h ↦ by omega)
  have hsum_le : ∑' m : ℕ, ‖(r : ℂ) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2)‖ ≤
      ∑' m : ℕ, (3 * s ^ 2) * (1 / 4 : ℝ) ^ m :=
    Summable.tsum_le_tsum hbound hts_norm htail_summ
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_le
  have htri := norm_add_le ((r : ℂ) ^ 2) (∑' m : ℕ, (r : ℂ) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(r : ℂ)) ((r : ℂ) ^ 2) (m + 2))
  have hsq : ‖(r : ℂ) ^ 2‖ = s ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  linarith [htri, (norm_tsum_le_tsum_norm hts_norm).trans hsum_le, hsq]

private lemma F1_est {r : ℝ} (hr : |r| ≤ 1 / 4) :
    ‖F1 (r : ℂ) - (1 + (r : ℂ))‖ ≤ 4 * |r| ^ 2 := by
  set s : ℝ := |r|
  have hs0 : 0 ≤ s := abs_nonneg r
  have hr1 : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hhasSum := MockTheta.FifthOrder.Fifth.hasSum.1
  have hs_summ : Summable (fun n : ℕ ↦ (r : ℂ) ^ (2 * n ^ 2 + 2 * n) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (n + 1)) :=
    (hhasSum (r : ℂ) hr1).2.2.2.1.of_norm
  unfold F1
  rw [hs_summ.tsum_eq_zero_add]
  have h0term : (r : ℂ) ^ (2 * 0 ^ 2 + 2 * 0) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) 1 = 1 / (1 - (r : ℂ)) := by
    simp [MockTheta.BaileyChain.qPochhammer]
  rw [h0term]
  have h1mr : 1 - (r : ℂ) ≠ 0 := by
    intro h0
    have h1 : (r : ℂ) = 1 := by linear_combination -h0
    have h2 : r = 1 := Complex.ofReal_injective h1
    have h3 : s = 1 := by simp [s, h2]
    linarith
  have h0err : ‖1 / (1 - (r : ℂ)) - (1 + (r : ℂ))‖ ≤ 2 * s ^ 2 := by
    have heq : 1 / (1 - (r : ℂ)) - (1 + (r : ℂ)) = (r : ℂ) ^ 2 / (1 - (r : ℂ)) := by
      field_simp [h1mr]; ring
    rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hlow : 1 / 2 ≤ ‖1 - (r : ℂ)‖ := by
      have htri : 1 - ‖(r : ℂ)‖ ≤ ‖(1 : ℂ) - (r : ℂ)‖ := by
        simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (r : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith
    rw [div_le_iff₀ (by linarith)]
    change s ^ 2 ≤ _
    nlinarith
  have htail_summ : Summable (fun m : ℕ ↦ (2 * s ^ 4) * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : ∀ m : ℕ, ‖(r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2)‖ ≤
      (2 * s ^ 4) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hden := (qPochhammer_real_bounds hr (m + 2)).1
    have hnum : s ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) ≤ s ^ 4 * (1 / 4 : ℝ) ^ m := by
      have hexp : 4 + m ≤ 2 * (m + 1) ^ 2 + 2 * (m + 1) := by nlinarith
      calc
        s ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) ≤ s ^ (4 + m) :=
          pow_le_pow_of_le_one hs0 (by linarith) hexp
        _ = s ^ 4 * s ^ m := pow_add s 4 m
        _ ≤ s ^ 4 * (1 / 4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hr m) (by positivity)
    rw [div_le_iff₀ (by linarith)]
    change s ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) ≤ _
    have hpos : 0 ≤ s ^ 4 * (1 / 4 : ℝ) ^ m := by positivity
    nlinarith
  have hts_norm : Summable (fun m : ℕ ↦ ‖(r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2)‖) :=
    (hhasSum (r : ℂ) hr1).2.2.2.1.comp_injective Nat.succ_injective
  have hsum_le : ∑' m : ℕ, ‖(r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2)‖ ≤
      ∑' m : ℕ, (2 * s ^ 4) * (1 / 4 : ℝ) ^ m :=
    Summable.tsum_le_tsum hbound hts_norm htail_summ
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_le
  have hsub : 1 / (1 - (r : ℂ)) + (∑' m : ℕ, (r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2)) - (1 + (r : ℂ)) =
      (1 / (1 - (r : ℂ)) - (1 + (r : ℂ))) +
        ∑' m : ℕ, (r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
          MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2) := by ring
  rw [hsub]
  have htri := norm_add_le (1 / (1 - (r : ℂ)) - (1 + (r : ℂ)))
    (∑' m : ℕ, (r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2))
  have hs4le : s ^ 4 ≤ (1 / 16 : ℝ) * s ^ 2 := by
    have : s ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [sq_nonneg s]
  have htail := (norm_tsum_le_tsum_norm hts_norm).trans hsum_le
  have h43 : (2 * s ^ 4) * (1 - 1 / 4 : ℝ)⁻¹ = (8 / 3 : ℝ) * s ^ 4 := by ring
  rw [h43] at htail
  calc
    ‖1 / (1 - (r : ℂ)) - (1 + (r : ℂ)) +
        ∑' m : ℕ, (r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
          MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2)‖
        ≤ ‖1 / (1 - (r : ℂ)) - (1 + (r : ℂ))‖ +
          ‖∑' m : ℕ, (r : ℂ) ^ (2 * (m + 1) ^ 2 + 2 * (m + 1)) /
            MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 2)‖ := htri
    _ ≤ 2 * s ^ 2 + (8 / 3 : ℝ) * s ^ 4 := add_le_add h0err htail
    _ ≤ 4 * s ^ 2 := by linarith [hs4le, sq_nonneg s]

private lemma phi1_inv_est {r : ℝ} (hr0 : r ≠ 0) (hr : |r| ≤ 1 / 4) :
    ‖(r : ℂ)⁻¹ * phi1 (-(r : ℂ)) - (-1)‖ ≤ 4 * |r| ^ 2 := by
  set s : ℝ := |r|
  have hs0 : 0 < s := abs_pos.mpr hr0
  have hnr1 : ‖-(r : ℂ)‖ < 1 := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hhasSum := MockTheta.FifthOrder.Fifth.hasSum.1
  have hs_summ : Summable (fun n : ℕ ↦ (-(r : ℂ)) ^ ((n + 1) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(-(r : ℂ))) ((-(r : ℂ)) ^ 2) n) :=
    (hhasSum (-(r : ℂ)) hnr1).2.2.2.2.2.2.2.1.of_norm
  unfold phi1
  rw [hs_summ.tsum_eq_zero_add]
  have h0term : (-(r : ℂ)) ^ ((0 + 1) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(-(r : ℂ))) ((-(r : ℂ)) ^ 2) 0 = -(r : ℂ) := by
    simp [MockTheta.BaileyChain.qPochhammer]
  rw [h0term]
  have hrC0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hsub : (r : ℂ)⁻¹ * (-(r : ℂ) + ∑' m : ℕ, (-(r : ℂ)) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (-(-(r : ℂ))) ((-(r : ℂ)) ^ 2) (m + 1)) - (-1) =
      (r : ℂ)⁻¹ * ∑' m : ℕ, (-(r : ℂ)) ^ ((m + 2) ^ 2) *
        MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1) := by
    simp only [neg_neg, neg_sq]; field_simp [hrC0]; ring
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have htail_summ : Summable (fun m : ℕ ↦ (3 * s ^ 4) * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : ∀ m : ℕ, ‖(-(r : ℂ)) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1)‖ ≤
      (3 * s ^ 4) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hupp := (qPochhammer_real_bounds hr (m + 1)).2
    have hnum : s ^ ((m + 2) ^ 2) ≤ s ^ 4 * (1 / 4 : ℝ) ^ m := by
      have hexp : 4 + m ≤ (m + 2) ^ 2 := by nlinarith
      calc
        s ^ ((m + 2) ^ 2) ≤ s ^ (4 + m) := pow_le_pow_of_le_one hs0.le (by linarith) hexp
        _ = s ^ 4 * s ^ m := pow_add s 4 m
        _ ≤ s ^ 4 * (1 / 4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hr m) (by positivity)
    calc
      s ^ ((m + 2) ^ 2) * ‖MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1)‖
          ≤ (s ^ 4 * (1 / 4 : ℝ) ^ m) * 3 := mul_le_mul hnum hupp (norm_nonneg _) (by positivity)
      _ = (3 * s ^ 4) * (1 / 4 : ℝ) ^ m := by ring
  have hts_norm : Summable (fun m : ℕ ↦ ‖(-(r : ℂ)) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1)‖) := by
    have h := (hhasSum (-(r : ℂ)) hnr1).2.2.2.2.2.2.2.1.comp_injective Nat.succ_injective
    simpa only [Function.comp_def, neg_neg, neg_sq] using h
  have hsum_le : ∑' m : ℕ, ‖(-(r : ℂ)) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1)‖ ≤
      ∑' m : ℕ, (3 * s ^ 4) * (1 / 4 : ℝ) ^ m :=
    Summable.tsum_le_tsum hbound hts_norm htail_summ
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_le
  have hnorm := (norm_tsum_le_tsum_norm hts_norm).trans hsum_le
  have hinv : s⁻¹ * (3 * s ^ 4 * (1 - 1 / 4)⁻¹) = 4 * s ^ 3 := by field_simp [hs0.ne']; ring
  have hle1 : s⁻¹ * ‖∑' m : ℕ, (-(r : ℂ)) ^ ((m + 2) ^ 2) *
      MockTheta.BaileyChain.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (m + 1)‖ ≤ 4 * s ^ 3 := by
    rw [← hinv]; exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hs0.le)
  have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  linarith

/-- **Lemma 11.5.4** (`p13:lem:indep`). The six functions `C₁, …, C₆` on `ℍ` are linearly
independent over `ℂ`. -/
theorem six_independent :
    LinearIndependent ℂ (fun j : Fin 6 ↦ component j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Eigenvalues of `τ ↦ τ + 2`: `μ_k = ee(λ_k / 240)` with `λ = (-8, 88, -2, 142)`
  let μ₀ : ℂ := ee (-(8 : ℂ) / 240)
  let μ₁ : ℂ := ee ((88 : ℂ) / 240)
  let μ₂ : ℂ := ee (-(2 : ℂ) / 240)
  let μ₃ : ℂ := ee ((142 : ℂ) / 240)
  have hee_ne_iff : ∀ a b : ℤ, ¬ ((240 : ℤ) ∣ (a - b)) →
      ee ((a : ℂ) / 240) ≠ ee ((b : ℂ) / 240) := by
    intro a b hndiv heq
    unfold ee at heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have h2piI : 2 * (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiff : ((a : ℂ) / 240 - (b : ℂ) / 240) * (2 * π * I) = (k : ℂ) * (2 * π * I) := by
      linear_combination hk
    have hrat : (a : ℂ) / 240 - (b : ℂ) / 240 = (k : ℂ) := mul_right_cancel₀ h2piI hdiff
    have hintC : ((a - b : ℤ) : ℂ) = ((240 * k : ℤ) : ℂ) := by
      push_cast; linear_combination 240 * hrat
    have hint : a - b = 240 * k := Int.cast_injective hintC
    exact hndiv ⟨k, hint⟩
  have hμ01 : μ₀ ≠ μ₁ := hee_ne_iff (-8) 88 (by decide)
  have hμ02 : μ₀ ≠ μ₂ := hee_ne_iff (-8) (-2) (by decide)
  have hμ03 : μ₀ ≠ μ₃ := hee_ne_iff (-8) 142 (by decide)
  have hμ12 : μ₁ ≠ μ₂ := hee_ne_iff 88 (-2) (by decide)
  have hμ13 : μ₁ ≠ μ₃ := hee_ne_iff 88 142 (by decide)
  have hμ23 : μ₂ ≠ μ₃ := hee_ne_iff (-2) 142 (by decide)
  let shift2 : ℕ → ℍ → ℍ := fun k τ ↦ ⟨(τ : ℂ) + 2 * (k : ℂ), by
    have : ((τ : ℂ) + 2 * (k : ℂ)).im = (τ : ℂ).im := by simp
    rw [this]; exact τ.im_pos⟩
  have hshift_q : ∀ (k : ℕ) (τ : ℍ),
      cexp (2 * π * I * ((shift2 k τ : ℍ) : ℂ)) = cexp (2 * π * I * (τ : ℂ)) := fun k τ ↦ by
    change cexp (2 * π * I * ((τ : ℂ) + 2 * (k : ℂ))) = _
    rw [show 2 * π * I * ((τ : ℂ) + 2 * (k : ℂ)) =
        2 * π * I * (τ : ℂ) + (((2 * k : ℕ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift_p : ∀ (k : ℕ) (τ : ℍ),
      cexp (π * I * ((shift2 k τ : ℍ) : ℂ)) = cexp (π * I * (τ : ℂ)) := fun k τ ↦ by
    change cexp (π * I * ((τ : ℂ) + 2 * (k : ℂ))) = _
    rw [show π * I * ((τ : ℂ) + 2 * (k : ℂ)) =
        π * I * (τ : ℂ) + ((k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have heig : ∀ (k : ℕ) (τ : ℍ),
      component 0 (shift2 k τ) = μ₀ ^ k * component 0 τ ∧
      component 1 (shift2 k τ) = μ₁ ^ k * component 1 τ ∧
      component 2 (shift2 k τ) = μ₂ ^ k * component 2 τ ∧
      component 3 (shift2 k τ) = μ₃ ^ k * component 3 τ ∧
      component 4 (shift2 k τ) = μ₂ ^ k * component 4 τ ∧
      component 5 (shift2 k τ) = μ₃ ^ k * component 5 τ := by
    intro k τ
    have hpow : ∀ r : ℂ, cexp (2 * π * I * r * ((shift2 k τ : ℍ) : ℂ)) =
        ee (2 * r) ^ k * cexp (2 * π * I * r * (τ : ℂ)) := fun r ↦ by
      rw [ee_pow]
      change cexp (2 * π * I * r * ((τ : ℂ) + 2 * (k : ℂ))) =
        cexp (2 * π * I * ((k : ℂ) * (2 * r))) * cexp (2 * π * I * r * (τ : ℂ))
      rw [← Complex.exp_add]; congr 1; ring
    have h49eq : ee (2 * (-49 / 240 : ℂ)) = μ₃ := by
      dsimp only [μ₃]; unfold ee
      rw [show 2 * π * I * (2 * (-49 / 240 : ℂ)) =
          2 * π * I * ((142 : ℂ) / 240) + ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    unfold component
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [F5_eval_0, F5_eval_0, hshift_q, hpow]
      have : ee (2 * (-1 / 60 : ℂ)) = μ₀ := by dsimp only [μ₀]; congr 1; ring
      rw [this]; ring
    · rw [F5_eval_1, F5_eval_1, hshift_q, hpow]
      have : ee (2 * (11 / 60 : ℂ)) = μ₁ := by dsimp only [μ₁]; congr 1; ring
      rw [this]; ring
    · rw [F5_eval_2, F5_eval_2, hshift_p, hpow]
      have : ee (2 * (-1 / 240 : ℂ)) = μ₂ := by dsimp only [μ₂]; congr 1; ring
      rw [this]; ring
    · rw [F5_eval_3, F5_eval_3, hshift_p, hpow, hpow, h49eq]
      have : ee (2 * (71 / 240 : ℂ)) = μ₃ := by dsimp only [μ₃]; congr 1; ring
      rw [this]; ring
    · rw [F5_eval_4, F5_eval_4, hshift_p, hpow]
      have : ee (2 * (-1 / 240 : ℂ)) = μ₂ := by dsimp only [μ₂]; congr 1; ring
      rw [this]; ring
    · rw [F5_eval_5, F5_eval_5, hshift_p, hpow, hpow, h49eq]
      have : ee (2 * (71 / 240 : ℂ)) = μ₃ := by dsimp only [μ₃]; congr 1; ring
      rw [this]; ring
  -- Split `∑ c_j C_j = 0` into the 4 eigenspaces `g₀, g₁, g₂, g₃`
  let g₀ : ℍ → ℂ := fun τ ↦ c 0 * component 0 τ
  let g₁ : ℍ → ℂ := fun τ ↦ c 1 * component 1 τ
  let g₂ : ℍ → ℂ := fun τ ↦ c 2 * component 2 τ + c 4 * component 4 τ
  let g₃ : ℍ → ℂ := fun τ ↦ c 3 * component 3 τ + c 5 * component 5 τ
  have heq_k : ∀ (k : ℕ) (τ : ℍ),
      μ₀ ^ k * g₀ τ + μ₁ ^ k * g₁ τ + μ₂ ^ k * g₂ τ + μ₃ ^ k * g₃ τ = 0 := by
    intro k τ
    have h0 := congrFun hc (shift2 k τ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_six] at h0
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := heig k τ
    rw [e0, e1, e2, e3, e4, e5] at h0
    dsimp only [g₀, g₁, g₂, g₃]
    linear_combination h0
  have hg_zero : ∀ τ : ℍ, g₀ τ = 0 ∧ g₁ τ = 0 ∧ g₂ τ = 0 ∧ g₃ τ = 0 := by
    intro τ
    have e0 := heq_k 0 τ; have e1 := heq_k 1 τ; have e2 := heq_k 2 τ; have e3 := heq_k 3 τ
    simp only [pow_zero, one_mul, pow_one] at e0 e1
    have f0 : (μ₀ - μ₃) * g₀ τ + (μ₁ - μ₃) * g₁ τ + (μ₂ - μ₃) * g₂ τ = 0 := by
      linear_combination e1 - μ₃ * e0
    have f1 : μ₀ * (μ₀ - μ₃) * g₀ τ + μ₁ * (μ₁ - μ₃) * g₁ τ + μ₂ * (μ₂ - μ₃) * g₂ τ = 0 := by
      linear_combination e2 - μ₃ * e1
    have f2 : μ₀ ^ 2 * (μ₀ - μ₃) * g₀ τ + μ₁ ^ 2 * (μ₁ - μ₃) * g₁ τ +
        μ₂ ^ 2 * (μ₂ - μ₃) * g₂ τ = 0 := by
      linear_combination e3 - μ₃ * e2
    have h0' : (μ₀ - μ₂) * (μ₀ - μ₃) * g₀ τ + (μ₁ - μ₂) * (μ₁ - μ₃) * g₁ τ = 0 := by
      linear_combination f1 - μ₂ * f0
    have h1' : μ₀ * (μ₀ - μ₂) * (μ₀ - μ₃) * g₀ τ + μ₁ * (μ₁ - μ₂) * (μ₁ - μ₃) * g₁ τ = 0 := by
      linear_combination f2 - μ₂ * f1
    have k0 : (μ₀ - μ₁) * (μ₀ - μ₂) * (μ₀ - μ₃) * g₀ τ = 0 := by
      linear_combination h1' - μ₁ * h0'
    have hg0 : g₀ τ = 0 := by
      have hne : (μ₀ - μ₁) * (μ₀ - μ₂) * (μ₀ - μ₃) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hμ01) (sub_ne_zero.mpr hμ02))
          (sub_ne_zero.mpr hμ03)
      exact (mul_eq_zero.mp k0).resolve_left hne
    have hg1 : g₁ τ = 0 := by
      rw [hg0, mul_zero, zero_add] at h0'
      have hne : (μ₁ - μ₂) * (μ₁ - μ₃) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hμ12) (sub_ne_zero.mpr hμ13)
      exact (mul_eq_zero.mp h0').resolve_left hne
    have hg2 : g₂ τ = 0 := by
      rw [hg0, hg1, mul_zero, mul_zero, add_zero, zero_add] at f0
      exact (mul_eq_zero.mp f0).resolve_left (sub_ne_zero.mpr hμ23)
    have hg3 : g₃ τ = 0 := by
      rw [hg0, hg1, hg2] at e0; linear_combination e0
    exact ⟨hg0, hg1, hg2, hg3⟩
  -- Values at `q = 0`: `f0 0 = 1`, `psi0 0 = 0`, `f1 0 = 1`, `psi1 0 = 1`
  have hf0_0 : f0 0 = 1 := by
    unfold f0
    rw [tsum_eq_single 0]
    · simp [MockTheta.BaileyChain.qPochhammer]
    · intro n hn; simp [zero_pow (pow_ne_zero 2 hn)]
  have hpsi0_0 : psi0 0 = 0 := by
    unfold psi0
    have hfun : (fun n : ℕ ↦ (0 : ℂ) ^ ((n + 1) * (n + 2) / 2) *
        MockTheta.BaileyChain.qPochhammer (-(0 : ℂ)) 0 n) = fun _ ↦ 0 := by
      funext n
      have hpos : (n + 1) * (n + 2) / 2 ≠ 0 := by
        have : 2 ≤ (n + 1) * (n + 2) := by nlinarith
        omega
      simp [zero_pow hpos]
    rw [hfun, tsum_zero]
  have hf1_0 : f1 0 = 1 := by
    unfold f1
    rw [tsum_eq_single 0]
    · simp [MockTheta.BaileyChain.qPochhammer]
    · intro n hn
      have hpos : n ^ 2 + n ≠ 0 := (Nat.add_pos_right _ (Nat.pos_of_ne_zero hn)).ne'
      simp [zero_pow hpos]
  have hpsi1_0 : psi1 0 = 1 := by
    unfold psi1
    rw [tsum_eq_single 0]
    · simp [MockTheta.BaileyChain.qPochhammer]
    · intro n hn
      have hpos : n * (n + 1) / 2 ≠ 0 := by
        cases n with
        | zero => exact absurd rfl hn
        | succ m =>
          have : 2 ≤ (m + 1) * (m + 1 + 1) := by nlinarith
          omega
      simp [zero_pow hpos]
  -- Evaluate along `τ_n = I * (n + 1)` where `s_n = exp(-π(n+1)) ∈ (0, 1/4]` and `q_n = s_n^2 → 0`
  let τseq : ℕ → ℍ := fun n ↦ ⟨I * ((n + 1 : ℕ) : ℂ), by simp; positivity⟩
  let sseq : ℕ → ℝ := fun n ↦ Real.exp (-π * ((n + 1 : ℕ) : ℝ))
  have hs_pos : ∀ n, 0 < sseq n := fun n ↦ Real.exp_pos _
  have hs_le4 : ∀ n, sseq n ≤ 1 / 4 := fun n ↦ by
    have h1 : -π * ((n + 1 : ℕ) : ℝ) ≤ -3 := by
      have hpi : 3 < π := Real.pi_gt_three
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have h2 : Real.exp (-3 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
      have he3 : (4 : ℝ) ≤ Real.exp 3 := by
        have : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      rw [inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
      linarith
    exact (Real.exp_le_exp.mpr h1).trans h2
  have hs_tend : Filter.Tendsto sseq Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun n : ℕ ↦ -π * ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atBot := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      simpa using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hnat
    exact Real.tendsto_exp_atBot.comp hlin
  have hp_seq : ∀ n, cexp (π * I * (τseq n : ℂ)) = (sseq n : ℂ) := fun n ↦ by
    dsimp only [τseq, sseq]
    rw [Complex.ofReal_exp]; congr 1
    have hI2 : I ^ 2 = -1 := I_sq
    push_cast; linear_combination (π : ℂ) * ((n : ℂ) + 1) * hI2
  have hq_seq : ∀ n, ee (τseq n : ℂ) = ((sseq n : ℂ) ^ 2) := fun n ↦ by
    unfold ee
    rw [show 2 * π * I * (τseq n : ℂ) = π * I * (τseq n : ℂ) + π * I * (τseq n : ℂ) by ring,
      Complex.exp_add, hp_seq, sq]
  have hq_tend : Filter.Tendsto (fun n ↦ (sseq n : ℂ) ^ 2) Filter.atTop (nhds (0 : ℂ)) := by
    have hsC : Filter.Tendsto (fun n ↦ (sseq n : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hs_tend
    simpa using hsC.pow 2
  -- Show `c 0 = 0` and `c 1 = 0` using continuity at `0` from `FifthOrder.Fifth.analyticAt`
  have han := MockTheta.FifthOrder.Fifth.analyticAt
  have hopen : IsOpen {q : ℂ | ‖q‖ < 1} := isOpen_lt continuous_norm continuous_const
  have h0mem : (0 : ℂ) ∈ {q : ℂ | ‖q‖ < 1} := by simp
  have hc0 : c 0 = 0 := by
    have hcont : ContinuousAt (fun q ↦ f0 q + 2 * psi0 q) 0 :=
      (han.1.continuousOn.continuousAt (hopen.mem_nhds h0mem)).add
        (continuousAt_const.mul (han.2.2.2.2.1.continuousOn.continuousAt (hopen.mem_nhds h0mem)))
    have hlim : Filter.Tendsto (fun n ↦ c 0 * (f0 ((sseq n : ℂ) ^ 2) + 2 * psi0 ((sseq n : ℂ) ^ 2)))
        Filter.atTop (nhds (c 0 * 1)) := by
      have h1 := (hcont.tendsto.comp hq_tend).const_mul (c 0)
      simpa [hf0_0, hpsi0_0] using h1
    have hzero : ∀ n, c 0 * (f0 ((sseq n : ℂ) ^ 2) + 2 * psi0 ((sseq n : ℂ) ^ 2)) = 0 := fun n ↦ by
      have h := (hg_zero (τseq n)).1
      dsimp only [g₀] at h
      rw [(component_eq_A (τseq n)).1] at h
      unfold A1 at h
      rw [hq_seq n] at h
      have he : ee (-(1 / 60 : ℂ) * (τseq n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left he
    have hlim0 : Filter.Tendsto (fun n ↦ c 0 * (f0 ((sseq n : ℂ) ^ 2) + 2 * psi0 ((sseq n : ℂ) ^ 2)))
        Filter.atTop (nhds 0) := by simp_rw [hzero]; exact tendsto_const_nhds
    have := tendsto_nhds_unique hlim hlim0
    simpa using this
  have hc1 : c 1 = 0 := by
    have hcont : ContinuousAt (fun q ↦ f1 q + 2 * psi1 q) 0 :=
      (han.2.1.continuousOn.continuousAt (hopen.mem_nhds h0mem)).add
        (continuousAt_const.mul (han.2.2.2.2.2.1.continuousOn.continuousAt (hopen.mem_nhds h0mem)))
    have hlim : Filter.Tendsto (fun n ↦ c 1 * (f1 ((sseq n : ℂ) ^ 2) + 2 * psi1 ((sseq n : ℂ) ^ 2)))
        Filter.atTop (nhds (c 1 * 3)) := by
      have h1 := (hcont.tendsto.comp hq_tend).const_mul (c 1)
      simpa [hf1_0, hpsi1_0, show (1 : ℂ) + 2 = 3 by norm_num] using h1
    have hzero : ∀ n, c 1 * (f1 ((sseq n : ℂ) ^ 2) + 2 * psi1 ((sseq n : ℂ) ^ 2)) = 0 := fun n ↦ by
      have h := (hg_zero (τseq n)).2.1
      dsimp only [g₁] at h
      rw [(component_eq_A (τseq n)).2.1] at h
      unfold A2 at h
      rw [hq_seq n] at h
      have he : ee ((11 / 60 : ℂ) * (τseq n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      exact (mul_eq_zero.mp (by linear_combination h)).resolve_left he
    have hlim0 : Filter.Tendsto (fun n ↦ c 1 * (f1 ((sseq n : ℂ) ^ 2) + 2 * psi1 ((sseq n : ℂ) ^ 2)))
        Filter.atTop (nhds 0) := by simp_rw [hzero]; exact tendsto_const_nhds
    have h3 := tendsto_nhds_unique hlim hlim0
    exact (mul_eq_zero.mp h3).resolve_right (by norm_num)
  -- Deduce `c 2 = 0` and `c 4 = 0` from `g₂ = 0`
  have ha_est : ∀ r : ℝ, |r| ≤ 1 / 4 →
      ‖(-1 + F0 (r : ℂ) + phi0 (-(r : ℂ))) - (1 - (r : ℂ))‖ ≤ 9 * |r| ^ 2 := by
    intro r hr
    have h1 := F0_est hr
    have h2 := phi0_est (r := -r) (by rwa [abs_neg])
    simp only [Complex.ofReal_neg, abs_neg] at h2
    have hsplit : (-1 + F0 (r : ℂ) + phi0 (-(r : ℂ))) - (1 - (r : ℂ)) =
        (F0 (r : ℂ) - 1) + (phi0 (-(r : ℂ)) - (1 + -(r : ℂ))) := by ring
    rw [hsplit]
    linarith [norm_add_le (F0 (r : ℂ) - 1) (phi0 (-(r : ℂ)) - (1 + -(r : ℂ)))]
  have hg2_seq : ∀ n,
      c 2 * (-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) +
      c 4 * (-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ)) = 0 := fun n ↦ by
    have h := (hg_zero (τseq n)).2.2.1
    dsimp only [g₂] at h
    unfold component at h
    rw [F5_eval_2, F5_eval_4, hp_seq n] at h
    have he : cexp (2 * π * I * (-1 / 240 : ℂ) * (τseq n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    exact (mul_eq_zero.mp (by linear_combination h)).resolve_left he
  have hc24_sum : c 2 + c 4 = 0 := by
    have ha_tend : ∀ sign : ℝ, |sign| = 1 →
        Filter.Tendsto (fun n ↦ -1 + F0 ((sign * sseq n : ℝ) : ℂ) +
            phi0 (-((sign * sseq n : ℝ) : ℂ))) Filter.atTop (nhds 1) := by
      intro sign hsign
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 : Filter.Tendsto (fun n ↦ sseq n + 9 * (sseq n) ^ 2) Filter.atTop (nhds 0) := by
        simpa using hs_tend.add ((hs_tend.pow 2).const_mul 9)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hr : |sign * sseq n| ≤ 1 / 4 := by
        rw [abs_mul, hsign, one_mul, abs_of_pos (hs_pos n)]; exact hs_le4 n
      have hest := ha_est (sign * sseq n) hr
      rw [abs_mul, hsign, one_mul, abs_of_pos (hs_pos n)] at hest
      have htri : ‖(-1 + F0 ((sign * sseq n : ℝ) : ℂ) + phi0 (-((sign * sseq n : ℝ) : ℂ))) - 1‖ ≤
          sseq n + 9 * (sseq n) ^ 2 := by
        have hsp : (-1 + F0 ((sign * sseq n : ℝ) : ℂ) + phi0 (-((sign * sseq n : ℝ) : ℂ))) - 1 =
            ((-1 + F0 ((sign * sseq n : ℝ) : ℂ) + phi0 (-((sign * sseq n : ℝ) : ℂ))) -
              (1 - ((sign * sseq n : ℝ) : ℂ))) - ((sign * sseq n : ℝ) : ℂ) := by ring
        rw [hsp]
        have hns : ‖((sign * sseq n : ℝ) : ℂ)‖ = sseq n := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsign, one_mul, abs_of_pos (hs_pos n)]
        linarith [norm_sub_le ((-1 + F0 ((sign * sseq n : ℝ) : ℂ) + phi0 (-((sign * sseq n : ℝ) : ℂ))) -
              (1 - ((sign * sseq n : ℝ) : ℂ))) ((sign * sseq n : ℝ) : ℂ)]
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
      rw [dist_eq_norm]; linarith
    have hlim1 := (ha_tend 1 (by norm_num)).const_mul (c 2)
    have hlim2 := (ha_tend (-1) (by norm_num)).const_mul (c 4)
    have hlim := hlim1.add hlim2
    simp only [one_mul, neg_one_mul, Complex.ofReal_neg, neg_neg, mul_one] at hlim
    have hlim0 : Filter.Tendsto (fun n ↦
        c 2 * (-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) +
        c 4 * (-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ))) Filter.atTop (nhds 0) := by
      simp_rw [hg2_seq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim0
  have hc2 : c 2 = 0 := by
    have hc4_eq : c 4 = -c 2 := by linear_combination hc24_sum
    have hdiff_zero : ∀ n, c 2 * (((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) -
        (-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ))) / (sseq n : ℂ)) = 0 := fun n ↦ by
      have h := hg2_seq n
      rw [hc4_eq] at h
      have h1 : c 2 * ((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) -
          (-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ))) = 0 := by linear_combination h
      rw [mul_div_assoc', h1, zero_div]
    have hdiff_tend : Filter.Tendsto (fun n ↦
        ((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) -
          (-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ))) / (sseq n : ℂ))
        Filter.atTop (nhds (-2 : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hs_tend.const_mul 18)) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsp : (sseq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos n).ne'
      have h1 := ha_est (sseq n) (by rw [abs_of_pos (hs_pos n)]; exact hs_le4 n)
      have h2 := ha_est (-sseq n) (by rw [abs_neg, abs_of_pos (hs_pos n)]; exact hs_le4 n)
      simp only [abs_of_pos (hs_pos n), abs_neg, Complex.ofReal_neg, neg_neg] at h1 h2
      have halg : ((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) -
            (-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ))) / (sseq n : ℂ) - (-2 : ℂ) =
          (((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) - (1 - (sseq n : ℂ))) -
            ((-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ)) - (1 - -(sseq n : ℂ)))) / (sseq n : ℂ) := by
        field_simp [hsp]; ring
      rw [dist_eq_norm, halg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs_pos n)]
      have hnum : ‖((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) - (1 - (sseq n : ℂ))) -
            ((-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ)) - (1 - -(sseq n : ℂ)))‖ ≤
          18 * (sseq n) ^ 2 := by
        linarith [norm_sub_le ((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) - (1 - (sseq n : ℂ)))
            ((-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ)) - (1 - -(sseq n : ℂ)))]
      have hdiv : 18 * (sseq n) ^ 2 / sseq n = 18 * sseq n := by
        field_simp [(hs_pos n).ne']
      have hNn := hN n hn
      rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hNn
      exact ((div_le_div_of_nonneg_right hnum (hs_pos n).le).trans_eq hdiv).trans_lt hNn
    have hlim := hdiff_tend.const_mul (c 2)
    have hlim0 : Filter.Tendsto (fun n ↦ c 2 * (((-1 + F0 (sseq n : ℂ) + phi0 (-(sseq n : ℂ))) -
        (-1 + F0 (-(sseq n : ℂ)) + phi0 (sseq n : ℂ))) / (sseq n : ℂ))) Filter.atTop (nhds 0) := by
      simp_rw [hdiff_zero]; exact tendsto_const_nhds
    have hres := tendsto_nhds_unique hlim hlim0
    exact (mul_eq_zero.mp hres).resolve_right (by norm_num)
  have hc4 : c 4 = 0 := by linear_combination hc24_sum - hc2
  -- Deduce `c 3 = 0` and `c 5 = 0` from `g₃ = 0`
  have hb_est : ∀ r : ℝ, r ≠ 0 → |r| ≤ 1 / 4 →
      ‖(F1 (r : ℂ) - (r : ℂ)⁻¹ * phi1 (-(r : ℂ))) - (2 + (r : ℂ))‖ ≤ 8 * |r| ^ 2 := by
    intro r hr0 hr
    have h1 := F1_est hr
    have h2 := phi1_inv_est hr0 hr
    have hsplit : (F1 (r : ℂ) - (r : ℂ)⁻¹ * phi1 (-(r : ℂ))) - (2 + (r : ℂ)) =
        (F1 (r : ℂ) - (1 + (r : ℂ))) - ((r : ℂ)⁻¹ * phi1 (-(r : ℂ)) - (-1)) := by ring
    rw [hsplit]
    linarith [norm_sub_le (F1 (r : ℂ) - (1 + (r : ℂ))) ((r : ℂ)⁻¹ * phi1 (-(r : ℂ)) - (-1))]
  have hg3_seq : ∀ n,
      c 3 * (F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) +
      c 5 * (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ)) = 0 := fun n ↦ by
    have h := (hg_zero (τseq n)).2.2.2
    dsimp only [g₃] at h
    unfold component at h
    rw [F5_eval_3, F5_eval_5, hp_seq n] at h
    have h49 : cexp (2 * π * I * (-49 / 240 : ℂ) * (τseq n : ℂ)) =
        cexp (2 * π * I * (71 / 240 : ℂ) * (τseq n : ℂ)) * (sseq n : ℂ)⁻¹ := by
      rw [← hp_seq n, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    rw [h49] at h
    have he : cexp (2 * π * I * (71 / 240 : ℂ) * (τseq n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hfact : cexp (2 * π * I * (71 / 240 : ℂ) * (τseq n : ℂ)) *
        (c 3 * (F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) +
         c 5 * (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ))) = 0 := by
      rw [inv_neg]; linear_combination h
    exact (mul_eq_zero.mp hfact).resolve_left he
  have hc35_sum : c 3 + c 5 = 0 := by
    have hb_tend : ∀ sign : ℝ, |sign| = 1 →
        Filter.Tendsto (fun n ↦ F1 ((sign * sseq n : ℝ) : ℂ) -
            ((sign * sseq n : ℝ) : ℂ)⁻¹ * phi1 (-((sign * sseq n : ℝ) : ℂ)))
          Filter.atTop (nhds 2) := by
      intro sign hsign
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 : Filter.Tendsto (fun n ↦ sseq n + 8 * (sseq n) ^ 2) Filter.atTop (nhds 0) := by
        simpa using hs_tend.add ((hs_tend.pow 2).const_mul 8)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsign0 : sign ≠ 0 := by intro h0; rw [h0, abs_zero] at hsign; norm_num at hsign
      have hr0 : sign * sseq n ≠ 0 := mul_ne_zero hsign0 (hs_pos n).ne'
      have hr : |sign * sseq n| ≤ 1 / 4 := by
        rw [abs_mul, hsign, one_mul, abs_of_pos (hs_pos n)]; exact hs_le4 n
      have hest := hb_est (sign * sseq n) hr0 hr
      rw [abs_mul, hsign, one_mul, abs_of_pos (hs_pos n)] at hest
      have htri : ‖(F1 ((sign * sseq n : ℝ) : ℂ) -
              ((sign * sseq n : ℝ) : ℂ)⁻¹ * phi1 (-((sign * sseq n : ℝ) : ℂ))) - 2‖ ≤
          sseq n + 8 * (sseq n) ^ 2 := by
        have hsp : (F1 ((sign * sseq n : ℝ) : ℂ) -
              ((sign * sseq n : ℝ) : ℂ)⁻¹ * phi1 (-((sign * sseq n : ℝ) : ℂ))) - 2 =
            ((F1 ((sign * sseq n : ℝ) : ℂ) -
              ((sign * sseq n : ℝ) : ℂ)⁻¹ * phi1 (-((sign * sseq n : ℝ) : ℂ))) -
              (2 + ((sign * sseq n : ℝ) : ℂ))) + ((sign * sseq n : ℝ) : ℂ) := by ring
        rw [hsp]
        have hns : ‖((sign * sseq n : ℝ) : ℂ)‖ = sseq n := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsign, one_mul, abs_of_pos (hs_pos n)]
        linarith [norm_add_le ((F1 ((sign * sseq n : ℝ) : ℂ) -
              ((sign * sseq n : ℝ) : ℂ)⁻¹ * phi1 (-((sign * sseq n : ℝ) : ℂ))) -
              (2 + ((sign * sseq n : ℝ) : ℂ))) ((sign * sseq n : ℝ) : ℂ)]
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
      rw [dist_eq_norm]; linarith
    have hlim1 := (hb_tend 1 (by norm_num)).const_mul (c 3)
    have hlim2 := (hb_tend (-1) (by norm_num)).const_mul (c 5)
    have hlim := hlim1.add hlim2
    simp only [one_mul, neg_one_mul, Complex.ofReal_neg, neg_neg] at hlim
    have hlim0 : Filter.Tendsto (fun n ↦
        c 3 * (F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) +
        c 5 * (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ)))
        Filter.atTop (nhds 0) := by
      simp_rw [hg3_seq]; exact tendsto_const_nhds
    have hres := tendsto_nhds_unique hlim hlim0
    have h2 : (c 3 + c 5) * 2 = 0 := by linear_combination hres
    exact (mul_eq_zero.mp h2).resolve_right (by norm_num)
  have hc3 : c 3 = 0 := by
    have hc5_eq : c 5 = -c 3 := by linear_combination hc35_sum
    have hdiff_zero : ∀ n, c 3 * (((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) -
        (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ))) / (sseq n : ℂ)) = 0 := fun n ↦ by
      have h := hg3_seq n
      rw [hc5_eq] at h
      have h1 : c 3 * ((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) -
          (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ))) = 0 := by linear_combination h
      rw [mul_div_assoc', h1, zero_div]
    have hdiff_tend : Filter.Tendsto (fun n ↦
        ((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) -
          (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ))) / (sseq n : ℂ))
        Filter.atTop (nhds (2 : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hs_tend.const_mul 16)) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsp : (sseq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos n).ne'
      have h1 := hb_est (sseq n) (hs_pos n).ne' (by rw [abs_of_pos (hs_pos n)]; exact hs_le4 n)
      have h2 := hb_est (-sseq n) (neg_ne_zero.mpr (hs_pos n).ne')
        (by rw [abs_neg, abs_of_pos (hs_pos n)]; exact hs_le4 n)
      simp only [abs_of_pos (hs_pos n), abs_neg, Complex.ofReal_neg, neg_neg] at h1 h2
      have halg : ((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) -
            (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ))) / (sseq n : ℂ) - (2 : ℂ) =
          (((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) - (2 + (sseq n : ℂ))) -
            ((F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ)) - (2 + -(sseq n : ℂ)))) /
            (sseq n : ℂ) := by
        field_simp [hsp]; ring
      rw [dist_eq_norm, halg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs_pos n)]
      have hnum : ‖((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) - (2 + (sseq n : ℂ))) -
            ((F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ)) - (2 + -(sseq n : ℂ)))‖ ≤
          16 * (sseq n) ^ 2 := by
        linarith [norm_sub_le
          ((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) - (2 + (sseq n : ℂ)))
          ((F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ)) - (2 + -(sseq n : ℂ)))]
      have hdiv : 16 * (sseq n) ^ 2 / sseq n = 16 * sseq n := by
        field_simp [(hs_pos n).ne']
      have hNn := hN n hn
      rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hNn
      exact ((div_le_div_of_nonneg_right hnum (hs_pos n).le).trans_eq hdiv).trans_lt hNn
    have hlim := hdiff_tend.const_mul (c 3)
    have hlim0 : Filter.Tendsto (fun n ↦ c 3 * (((F1 (sseq n : ℂ) - (sseq n : ℂ)⁻¹ * phi1 (-(sseq n : ℂ))) -
        (F1 (-(sseq n : ℂ)) - (-(sseq n : ℂ))⁻¹ * phi1 (sseq n : ℂ))) / (sseq n : ℂ)))
        Filter.atTop (nhds 0) := by
      simp_rw [hdiff_zero]; exact tendsto_const_nhds
    have hres := tendsto_nhds_unique hlim hlim0
    exact (mul_eq_zero.mp hres).resolve_right (by norm_num)
  have hc5 : c 5 = 0 := by linear_combination hc35_sum - hc3
  intro j
  fin_cases j <;> assumption

/-- Generator letter for positive words in `{S, T}` (Lemma `p13:lem:Rgamma`). -/
inductive STLetter where
  | S
  | T
  deriving DecidableEq

/-- `SL(2, ℤ)` matrix of an `STLetter`. -/
def STLetter.toSL2Z : STLetter → SL(2, ℤ)
  | .S => ModularGroup.S
  | .T => ModularGroup.T

/-- The `6 × 6` generator matrix `ρ(T) = T₅` of Lemma `p13:lem:Rgamma`. -/
noncomputable def rhoT : Matrix (Fin 6) (Fin 6) ℂ :=
  MockTheta.FifthOrder.Fifth.T5

/-- The `6 × 6` generator matrix `ρ(S) = e(-1/8) (2/√5) M₅` of Lemma `p13:lem:Rgamma`. -/
noncomputable def rhoS : Matrix (Fin 6) (Fin 6) ℂ :=
  ee (-(1 / 8 : ℂ)) • ((2 / (Real.sqrt 5 : ℂ)) • MockTheta.FifthOrder.Fifth.M5C)

/-- Matrix `ρ(x)` for a single letter `x ∈ {S, T}`. -/
noncomputable def STLetter.toRho : STLetter → Matrix (Fin 6) (Fin 6) ℂ
  | .S => rhoS
  | .T => rhoT

/-- Product `γ_w ∈ SL(2, ℤ)` of a positive word `w`. -/
def wordSL2Z (w : List STLetter) : SL(2, ℤ) :=
  (w.map STLetter.toSL2Z).prod

/-- Product `ρ(w) ∈ M₆(ℂ)` of a positive word `w`. -/
noncomputable def wordRho (w : List STLetter) : Matrix (Fin 6) (Fin 6) ℂ :=
  (w.map STLetter.toRho).prod

/-- Cocycle sign `ε_w ∈ {±1}` of a positive word `w` (Lemma `p13:lem:Rgamma`):
`ε_{[]} = 1`, `ε_{[x]} = 1`, and `ε_{w ++ [x]} = κ(γ_w, x) ε_w`. -/
noncomputable def wordEps : List STLetter → ℂ
  | [] => 1
  | [_] => 1
  | x :: y :: rest => kappa x.toSL2Z (wordSL2Z (y :: rest)) * wordEps (y :: rest)

/-- Componentwise weight-`1/2` slash of a `ℂ⁶`-valued function on `ℍ`. -/
noncomputable def slashVec (f : ℍ → Fin 6 → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : Fin 6 → ℂ :=
  fun j ↦ slashHalf (fun w ↦ f w j) γ τ

/-- The unique slash matrix `R(γ) ∈ M₆(ℂ)` of Lemma `p13:lem:Rgamma`, defined by choosing a
positive word `w` with `γ_w = γ` (uniqueness is proved in `R_gamma`). -/
noncomputable def Rmat (γ : SL(2, ℤ)) : Matrix (Fin 6) (Fin 6) ℂ :=
  let w : List STLetter :=
    (Classical.choose (SL2Z_positive_word γ)).map (fun g ↦ if g = ModularGroup.S then .S else .T)
  wordEps w • wordRho w

private lemma rg_slash_lin (f : ℍ → Fin 6 → ℂ) (M : Matrix (Fin 6) (Fin 6) ℂ) (γ : SL(2, ℤ))
    (τ : ℍ) : slashVec (fun w ↦ M *ᵥ f w) γ τ = M *ᵥ slashVec f γ τ := by
  funext j
  simp only [slashVec, slashHalf, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma rg_slash_smul (f : ℍ → Fin 6 → ℂ) (c : ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    slashVec (fun w ↦ c • f w) γ τ = c • slashVec f γ τ := by
  funext j
  simp only [slashVec, slashHalf, Pi.smul_apply, smul_eq_mul]
  ring

private lemma rg_cocycle (f : ℍ → Fin 6 → ℂ) (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) :
    slashVec (fun w ↦ slashVec f γ₁ w) γ₂ τ = kappa γ₁ γ₂ • slashVec f (γ₁ * γ₂) τ := by
  funext j
  exact (slash_cocycle γ₁ γ₂).2 (fun w ↦ f w j) τ

private lemma rg_kappa_sq (γ₁ γ₂ : SL(2, ℤ)) : kappa γ₁ γ₂ * kappa γ₁ γ₂ = 1 := by
  rcases (slash_cocycle γ₁ γ₂).1 with h | h <;> rw [h] <;> norm_num

/-- Part (a): the law along a positive word. -/
private lemma rg_word (f : ℍ → Fin 6 → ℂ)
    (hT : ∀ τ : ℍ, slashVec f ModularGroup.T τ = rhoT *ᵥ f τ)
    (hS : ∀ τ : ℍ, slashVec f ModularGroup.S τ = rhoS *ᵥ f τ) :
    ∀ (w : List STLetter), w ≠ [] → ∀ τ : ℍ,
      slashVec f (wordSL2Z w) τ = (wordEps w • wordRho w) *ᵥ f τ := by
  have hx : ∀ x : STLetter, slashVec f x.toSL2Z = fun w ↦ x.toRho *ᵥ f w := fun x => by
    funext τ; cases x
    · exact hS τ
    · exact hT τ
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons x rest ih =>
    intro _ τ
    cases rest with
    | nil =>
      simp only [wordSL2Z, wordRho, wordEps, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, one_smul]
      rw [hx x]
    | cons y rest' =>
      have ih' := ih (List.cons_ne_nil y rest')
      have hw : wordSL2Z (x :: y :: rest') = x.toSL2Z * wordSL2Z (y :: rest') := by
        simp [wordSL2Z]
      have hr : wordRho (x :: y :: rest') = x.toRho * wordRho (y :: rest') := by
        simp [wordRho]
      have he : wordEps (x :: y :: rest') = kappa x.toSL2Z (wordSL2Z (y :: rest')) *
          wordEps (y :: rest') := rfl
      have hcoc := rg_cocycle f x.toSL2Z (wordSL2Z (y :: rest')) τ
      rw [hx x, rg_slash_lin, ih' τ] at hcoc
      set κ := kappa x.toSL2Z (wordSL2Z (y :: rest'))
      have hκ := rg_kappa_sq x.toSL2Z (wordSL2Z (y :: rest'))
      rw [hw, hr, he]
      have : slashVec f (x.toSL2Z * wordSL2Z (y :: rest')) τ =
          κ • (x.toRho *ᵥ (wordEps (y :: rest') • wordRho (y :: rest')) *ᵥ f τ) := by
        rw [hcoc, smul_smul, hκ, one_smul]
      rw [this, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mul_smul, Matrix.smul_mulVec, smul_smul]

/-- The `T`- and `S`-laws of a vector with `FifthOrder`'s transformation laws. -/
private lemma rg_TS (G : ℂ → Fin 6 → ℂ)
    (hT : ∀ τ : ℂ, 0 < τ.im → G (τ + 1) = MockTheta.FifthOrder.Fifth.T5 *ᵥ G τ)
    (hS : ∀ τ : ℂ, 0 < τ.im → G (-1 / τ) = sqrtBranch (-I * τ) •
      ((2 / (Real.sqrt 5 : ℂ)) • (MockTheta.FifthOrder.Fifth.M5C *ᵥ G τ))) :
    (∀ τ : ℍ, slashVec (fun w ↦ G (w : ℂ)) ModularGroup.T τ = rhoT *ᵥ G (τ : ℂ)) ∧
    (∀ τ : ℍ, slashVec (fun w ↦ G (w : ℂ)) ModularGroup.S τ = rhoS *ᵥ G (τ : ℂ)) := by
  constructor
  · intro τ
    funext j
    have hT' := hT τ τ.im_pos
    simp only [slashVec, slashHalf, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    have h10 : (ModularGroup.T 1 0 : ℂ) = 0 := by simp [ModularGroup.T]
    have h11 : (ModularGroup.T 1 1 : ℂ) = 1 := by simp [ModularGroup.T]
    rw [h10, h11, zero_mul, zero_add, show sqrtBranch 1 = 1 by
      rw [MockTheta.LerchSums.sqrtBranch]; simp, inv_one, one_mul]
    push_cast
    rw [add_comm, hT']
    rfl
  · intro τ
    funext j
    have hS' := hS τ τ.im_pos
    simp only [slashVec, slashHalf, UpperHalfPlane.modular_S_smul]
    have h10 : (ModularGroup.S 1 0 : ℂ) = 1 := by simp [ModularGroup.S]
    have h11 : (ModularGroup.S 1 1 : ℂ) = 0 := by simp [ModularGroup.S]
    rw [h10, h11, one_mul, add_zero]
    rw [show (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) by rw [inv_neg, neg_div, one_div], hS',
      (MockTheta.LerchSums.sqrt_neg_I_mul τ).1]
    have hs0 : sqrtBranch (τ : ℂ) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (UpperHalfPlane.ne_zero τ)
    simp only [rhoS, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec]
    have hee : ee (-(1 / 8 : ℂ)) = cexp (-(π * I / 4)) := by
      unfold ee; congr 1; ring
    rw [hee]
    field_simp

/-- **Lemma 11.5.5** (`p13:lem:Rgamma`). Properties of the slash matrices `R(γ)`:
(a) any vector `f : ℍ → ℂ⁶` satisfying the `T`- and `S`-laws transforms under every positive word
`w` by `ε_w ρ(w)`;
(b) `R(γ)` is the unique matrix with `F₅ | γ = R(γ) F₅`, equals `ε_w ρ(w)` for every positive word
`w` representing `γ`, and satisfies `R(I) = I₆` and `R(γ₁ γ₂) = κ(γ₁, γ₂) R(γ₁) R(γ₂)`;
(c) the completed vectors `H_{5, 1}`, `H_{5, 2}` of `FifthOrder` transform by the same matrix `R(γ)`. -/
theorem R_gamma :
    (∀ (f : ℍ → Fin 6 → ℂ),
      (∀ τ : ℍ, slashVec f ModularGroup.T τ = rhoT *ᵥ f τ) →
      (∀ τ : ℍ, slashVec f ModularGroup.S τ = rhoS *ᵥ f τ) →
      ∀ (w : List STLetter), w ≠ [] → ∀ τ : ℍ,
        slashVec f (wordSL2Z w) τ = (wordEps w • wordRho w) *ᵥ f τ) ∧
    (∀ γ : SL(2, ℤ),
      (∀ τ : ℍ, slashVec (fun w j ↦ component j w) γ τ = Rmat γ *ᵥ (fun j ↦ component j τ)) ∧
      (∀ M : Matrix (Fin 6) (Fin 6) ℂ,
        (∀ τ : ℍ, slashVec (fun w j ↦ component j w) γ τ = M *ᵥ (fun j ↦ component j τ)) →
        M = Rmat γ) ∧
      (∀ w : List STLetter, w ≠ [] → wordSL2Z w = γ → Rmat γ = wordEps w • wordRho w)) ∧
    Rmat 1 = 1 ∧
    (∀ γ₁ γ₂ : SL(2, ℤ), Rmat (γ₁ * γ₂) = kappa γ₁ γ₂ • (Rmat γ₁ * Rmat γ₂)) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ),
      slashVec (fun w ↦ MockTheta.FifthOrder.Fifth.H51 (w : ℂ)) γ τ =
        Rmat γ *ᵥ MockTheta.FifthOrder.Fifth.H51 (τ : ℂ) ∧
      slashVec (fun w ↦ MockTheta.FifthOrder.Fifth.H52 (w : ℂ)) γ τ =
        Rmat γ *ᵥ MockTheta.FifthOrder.Fifth.H52 (τ : ℂ)) := by
  set C : ℍ → Fin 6 → ℂ := fun w j ↦ component j w with hCdef
  obtain ⟨-, hF5T, hF5S⟩ := MockTheta.FifthOrder.Fifth.F5_modular
  have hCTS := rg_TS MockTheta.FifthOrder.Fifth.F5 hF5T hF5S
  have hCT : ∀ τ : ℍ, slashVec C ModularGroup.T τ = rhoT *ᵥ C τ := hCTS.1
  have hCS : ∀ τ : ℍ, slashVec C ModularGroup.S τ = rhoS *ᵥ C τ := hCTS.2
  have hTS : ModularGroup.T ≠ ModularGroup.S := by
    intro h; have := congrArg (fun g : SL(2, ℤ) ↦ g 0 0) h; simp [ModularGroup.T, ModularGroup.S] at this
  have hRw : ∀ γ : SL(2, ℤ), ∃ w : List STLetter, w ≠ [] ∧ wordSL2Z w = γ ∧
      Rmat γ = wordEps w • wordRho w := by
    intro γ
    obtain ⟨hne, hST, hprod⟩ := Classical.choose_spec (SL2Z_positive_word γ)
    refine ⟨(Classical.choose (SL2Z_positive_word γ)).map
      (fun g ↦ if g = ModularGroup.S then STLetter.S else STLetter.T), by simpa using hne, ?_, rfl⟩
    have hg : ∀ g ∈ Classical.choose (SL2Z_positive_word γ),
        (if g = ModularGroup.S then STLetter.S else STLetter.T).toSL2Z = g := by
      intro g hgm
      rcases hST g hgm with rfl | rfl
      · simp [STLetter.toSL2Z]
      · simp [STLetter.toSL2Z, hTS]
    simp only [wordSL2Z, List.map_map]
    rw [List.map_congr_left (fun g hgm => by simpa using hg g hgm), List.map_id']
    exact hprod
  have hlaw : ∀ G : ℍ → Fin 6 → ℂ, (∀ τ : ℍ, slashVec G ModularGroup.T τ = rhoT *ᵥ G τ) →
      (∀ τ : ℍ, slashVec G ModularGroup.S τ = rhoS *ᵥ G τ) →
      ∀ (γ : SL(2, ℤ)) (τ : ℍ), slashVec G γ τ = Rmat γ *ᵥ G τ := by
    intro G hT hS γ τ
    obtain ⟨w, hw, hwγ, hR⟩ := hRw γ
    rw [hR, ← hwγ]
    exact rg_word G hT hS w hw τ
  have huniq : ∀ (γ : SL(2, ℤ)) (M : Matrix (Fin 6) (Fin 6) ℂ),
      (∀ τ : ℍ, slashVec C γ τ = M *ᵥ C τ) → M = Rmat γ := by
    intro γ M hM
    have h1 : ∀ τ : ℍ, (M - Rmat γ) *ᵥ C τ = 0 := fun τ => by
      rw [Matrix.sub_mulVec, ← hM τ, hlaw C hCT hCS γ τ, sub_self]
    have hli := Fintype.linearIndependent_iff.1 six_independent
    ext j k
    have h2 := hli (fun k ↦ (M - Rmat γ) j k) (by
      funext τ
      have := congrFun (h1 τ) j
      simpa [Matrix.mulVec, dotProduct, C, Finset.sum_apply] using this)
    exact sub_eq_zero.1 (h2 k)
  have hC1 : ∀ τ : ℍ, slashVec C 1 τ = (1 : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ C τ := by
    intro τ
    rw [Matrix.one_mulVec]
    funext j
    simp only [slashVec, slashHalf, one_smul]
    have : sqrtBranch (((1 : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((1 : SL(2, ℤ)) 1 1 : ℂ)) = 1 := by
      simp [MockTheta.LerchSums.sqrtBranch]
    rw [this, inv_one, one_mul]
  refine ⟨fun f hT hS w hw τ => rg_word f hT hS w hw τ, fun γ => ⟨hlaw C hCT hCS γ, huniq γ,
    fun w hw hwγ => (huniq γ _ (fun τ => by rw [← hwγ]; exact rg_word C hCT hCS w hw τ)).symm⟩,
    (huniq 1 1 hC1).symm, fun γ₁ γ₂ => ?_, fun γ τ => ?_⟩
  · refine (huniq (γ₁ * γ₂) _ fun τ => ?_).symm
    have hcoc := rg_cocycle C γ₁ γ₂ τ
    have h1 : (fun w ↦ slashVec C γ₁ w) = fun w ↦ Rmat γ₁ *ᵥ C w :=
      funext fun w => hlaw C hCT hCS γ₁ w
    rw [h1, rg_slash_lin, hlaw C hCT hCS γ₂ τ] at hcoc
    have hκ := rg_kappa_sq γ₁ γ₂
    calc slashVec C (γ₁ * γ₂) τ = kappa γ₁ γ₂ • (kappa γ₁ γ₂ • slashVec C (γ₁ * γ₂) τ) := by
          rw [smul_smul, hκ, one_smul]
      _ = (kappa γ₁ γ₂ • (Rmat γ₁ * Rmat γ₂)) *ᵥ C τ := by
          rw [← hcoc, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  · obtain ⟨-, -, h1T, h1S, -, -⟩ := MockTheta.FifthOrder.Fifth.prop410
    obtain ⟨-, -, h2T, h2S, -, -⟩ := MockTheta.FifthOrder.Fifth.prop413
    have hH1 := rg_TS MockTheta.FifthOrder.Fifth.H51 h1T h1S
    have hH2 := rg_TS MockTheta.FifthOrder.Fifth.H52 h2T h2S
    exact ⟨hlaw _ hH1.1 hH1.2 γ τ, hlaw _ hH2.1 hH2.2 γ τ⟩

private lemma rf_kappa (γ₁ γ₂ : SL(2, ℤ)) : kappa γ₁ γ₂ = 1 ∨ kappa γ₁ γ₂ = -1 :=
  (slash_cocycle γ₁ γ₂).1

private lemma rf_eps (w : List STLetter) : wordEps w = 1 ∨ wordEps w = -1 := by
  induction w with
  | nil => left; rfl
  | cons x rest ih =>
    cases rest with
    | nil => left; rfl
    | cons y rest' =>
      show kappa x.toSL2Z (wordSL2Z (y :: rest')) * wordEps (y :: rest') = 1 ∨
        kappa x.toSL2Z (wordSL2Z (y :: rest')) * wordEps (y :: rest') = -1
      rcases rf_kappa x.toSL2Z (wordSL2Z (y :: rest')) with h | h <;> rcases ih with h' | h' <;>
        simp [h, h']

private lemma rf_eps_sq (w : List STLetter) : wordEps w * wordEps w = 1 := by
  rcases rf_eps w with h | h <;> rw [h] <;> norm_num

private lemma rf_wordRho_append (w₁ w₂ : List STLetter) :
    wordRho (w₁ ++ w₂) = wordRho w₁ * wordRho w₂ := by
  simp [wordRho, List.map_append, List.prod_append]

/-- A matrix `R(γ)` is invertible. -/
private lemma rf_Rmat_unit (γ : SL(2, ℤ)) :
    Rmat γ * (kappa γ γ⁻¹ • Rmat γ⁻¹) = 1 := by
  have h := R_gamma.2.2.2.1 γ γ⁻¹
  rw [mul_inv_cancel, R_gamma.2.2.1] at h
  rw [Matrix.mul_smul]; exact h.symm

/-- The unit of `GL₆(ℂ)` given by `R(γ)`. -/
private noncomputable def rfUnit (γ : SL(2, ℤ)) : GL (Fin 6) ℂ :=
  ⟨Rmat γ, kappa γ γ⁻¹ • Rmat γ⁻¹, rf_Rmat_unit γ, mul_eq_one_comm.1 (rf_Rmat_unit γ)⟩

private lemma rf_Rmat_T : Rmat ModularGroup.T = rhoT := by
  have := (R_gamma.2.1 ModularGroup.T).2.2 [STLetter.T] (by simp) (by simp [wordSL2Z, STLetter.toSL2Z])
  rw [this]; simp [wordEps, wordRho, STLetter.toRho]

private lemma rf_Rmat_S : Rmat ModularGroup.S = rhoS := by
  have := (R_gamma.2.1 ModularGroup.S).2.2 [STLetter.S] (by simp) (by simp [wordSL2Z, STLetter.toSL2Z])
  rw [this]; simp [wordEps, wordRho, STLetter.toRho]

private lemma rf_ee8 : ee (1 / 8 : ℂ) * ee (-(1 / 8 : ℂ)) = 1 := by
  unfold ee; rw [← Complex.exp_add]; simp

private lemma rf_ee8_pow : ee (1 / 8 : ℂ) ^ 8 = 1 := by
  unfold ee; rw [← Complex.exp_nat_mul]
  rw [show ((8 : ℕ) : ℂ) * (2 * π * I * (1 / 8 : ℂ)) = (1 : ℤ) * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I 1

private lemma rf_offdiag {M : Matrix (Fin 6) (Fin 6) ℂ} (h : ∀ j k : Fin 6, j ≠ k → M j k = 0) :
    M = Matrix.diagonal (fun i ↦ M i i) := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [h j k hjk, Matrix.diagonal_apply_ne _ hjk]

private lemma rf_row {M : Matrix (Fin 6) (Fin 6) ℂ} (h : ∀ j k : Fin 6, j ≠ k → M j k = 0)
    (v : Fin 6 → ℂ) (j : Fin 6) : (M *ᵥ v) j = M j j * v j := by
  calc (M *ᵥ v) j = (Matrix.diagonal (fun i ↦ M i i) *ᵥ v) j := by rw [← rf_offdiag h]
    _ = M j j * v j := by rw [Matrix.mulVec_diagonal]

/-- **Theorem 11.5.6** (`p13:thm:finiteimage`). The subgroup of `GL₆(ℂ)` generated by `T₅` and
`(2/√5) M₅` is finite; `Γ♯ = {γ | R(γ) diagonal}` has finite index in `SL(2, ℤ)`; and each
component of `F₅`, `H_{5, 1}`, `H_{5, 2}` transforms under `Γ♯` by the finite-image multiplier
`R_{kk}(γ)`. -/
theorem rho_finite :
    (∃ (uT uS : GL (Fin 6) ℂ),
      (uT : Matrix (Fin 6) (Fin 6) ℂ) = rhoT ∧
      (uS : Matrix (Fin 6) (Fin 6) ℂ) = (2 / (Real.sqrt 5 : ℂ)) • MockTheta.FifthOrder.Fifth.M5C ∧
      (Subgroup.closure ({uT, uS} : Set (GL (Fin 6) ℂ)) : Set (GL (Fin 6) ℂ)).Finite) ∧
    ∃ Γsharp : Subgroup SL(2, ℤ),
      (∀ γ : SL(2, ℤ), γ ∈ Γsharp ↔ ∀ j k : Fin 6, j ≠ k → Rmat γ j k = 0) ∧
      Γsharp.FiniteIndex ∧
      ∀ j : Fin 6,
        (Set.range (fun γ : Γsharp ↦ Rmat γ.1 j j)).Finite ∧
        ∀ (γ : Γsharp) (τ : ℍ),
          slashHalf (component j) γ.1 τ = Rmat γ.1 j j * component j τ ∧
          slashHalf (fun w ↦ MockTheta.FifthOrder.Fifth.H51 (w : ℂ) j) γ.1 τ =
            Rmat γ.1 j j * MockTheta.FifthOrder.Fifth.H51 (τ : ℂ) j ∧
          slashHalf (fun w ↦ MockTheta.FifthOrder.Fifth.H52 (w : ℂ) j) γ.1 τ =
            Rmat γ.1 j j * MockTheta.FifthOrder.Fifth.H52 (τ : ℂ) j := by
  choose Γj εj hfi hfin hmod using six_forms_finite_index
  set Γ2 : Subgroup SL(2, ℤ) := ⨅ j, Γj j with hΓ2def
  have hΓ2 : Γ2.FiniteIndex := Subgroup.finiteIndex_iInf fun j => hfi j
  have hmem : ∀ {h : SL(2, ℤ)}, h ∈ Γ2 → ∀ j, h ∈ Γj j := fun hh j => Subgroup.mem_iInf.1 hh j
  have hdiag : ∀ (h : SL(2, ℤ)) (hh : h ∈ Γ2),
      Rmat h = Matrix.diagonal (fun k ↦ (εj k ⟨h, hmem hh k⟩ : ℂ)) := by
    intro h hh
    refine ((R_gamma.2.1 h).2.1 _ fun τ => ?_).symm
    funext k
    rw [Matrix.mulVec_diagonal]
    exact hmod k ⟨h, hmem hh k⟩ τ
  -- finitely many matrices `R(γ)`
  set E : Fin 6 → Set ℂ := fun k ↦ Set.range (fun g : Γj k ↦ (εj k g : ℂ))
  have hE : ∀ k, (E k).Finite := fun k => by
    refine ((hfin k).image (fun u : ℂˣ ↦ (u : ℂ))).subset ?_
    rintro _ ⟨g, rfl⟩; exact ⟨εj k g, ⟨g, rfl⟩, rfl⟩
  set Dset : Set (Matrix (Fin 6) (Fin 6) ℂ) := Matrix.diagonal '' (Set.pi Set.univ E)
  have hD : Dset.Finite := (Set.Finite.pi fun k => hE k).image _
  haveI : Finite (SL(2, ℤ) ⧸ Γ2) := Subgroup.finite_quotient_of_finiteIndex
  set X : Set (Matrix (Fin 6) (Fin 6) ℂ) :=
    (fun p : ℂ × (SL(2, ℤ) ⧸ Γ2) × Matrix (Fin 6) (Fin 6) ℂ ↦
      p.1 • (Rmat (Quotient.out p.2.1) * p.2.2)) '' (({1, -1} : Set ℂ) ×ˢ (Set.univ ×ˢ Dset))
  have hX : X.Finite := ((Set.toFinite _).prod (Set.finite_univ.prod hD)).image _
  have hRX : ∀ γ, Rmat γ ∈ X := by
    intro γ
    obtain ⟨⟨g, hg⟩, hgq⟩ := QuotientGroup.mk_out_eq_mul Γ2 γ
    have hγ : γ = Quotient.out (QuotientGroup.mk γ : SL(2, ℤ) ⧸ Γ2) * g⁻¹ := by
      rw [hgq]; group
    have hmult := R_gamma.2.2.2.1 (Quotient.out (QuotientGroup.mk γ : SL(2, ℤ) ⧸ Γ2)) g⁻¹
    refine ⟨(kappa (Quotient.out (QuotientGroup.mk γ : SL(2, ℤ) ⧸ Γ2)) g⁻¹,
      (QuotientGroup.mk γ : SL(2, ℤ) ⧸ Γ2), Rmat g⁻¹), ⟨?_, Set.mem_univ _, ?_⟩, ?_⟩
    · rcases rf_kappa (Quotient.out (QuotientGroup.mk γ : SL(2, ℤ) ⧸ Γ2)) g⁻¹ with h | h <;>
        simp [h]
    · rw [hdiag g⁻¹ (Γ2.inv_mem hg)]
      exact ⟨_, fun k _ => ⟨_, rfl⟩, rfl⟩
    · show kappa _ g⁻¹ • (Rmat _ * Rmat g⁻¹) = Rmat γ
      rw [← hmult, ← hγ]
  -- roots of unity
  set Cr : Set ℂ := {c | c ^ 8 = 1}
  have hCr : Cr.Finite := by
    refine ((Polynomial.nthRoots 8 (1 : ℂ)).toFinset.finite_toSet).subset fun c hc => ?_
    simp only [Multiset.mem_toFinset, Finset.mem_coe]
    exact (Polynomial.mem_nthRoots (by norm_num)).2 hc
  set Z : Set (Matrix (Fin 6) (Fin 6) ℂ) :=
    {1} ∪ (fun p : ℂ × Matrix (Fin 6) (Fin 6) ℂ ↦ p.1 • p.2) '' (Cr ×ˢ X)
  have hZ : Z.Finite := (Set.finite_singleton _).union ((hCr.prod hX).image _)
  -- the generators
  set uT : GL (Fin 6) ℂ := rfUnit ModularGroup.T
  have huT : (uT : Matrix (Fin 6) (Fin 6) ℂ) = rhoT := rf_Rmat_T
  have hSinv := rf_Rmat_unit ModularGroup.S
  have hS1 : (ee (1 / 8 : ℂ) • Rmat ModularGroup.S) *
      (ee (-(1 / 8 : ℂ)) • (kappa ModularGroup.S ModularGroup.S⁻¹ • Rmat ModularGroup.S⁻¹)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, rf_ee8, one_smul, hSinv]
  set uS : GL (Fin 6) ℂ := ⟨ee (1 / 8 : ℂ) • Rmat ModularGroup.S,
    ee (-(1 / 8 : ℂ)) • (kappa ModularGroup.S ModularGroup.S⁻¹ • Rmat ModularGroup.S⁻¹), hS1,
    mul_eq_one_comm.1 hS1⟩
  have huS : (uS : Matrix (Fin 6) (Fin 6) ℂ) =
      (2 / (Real.sqrt 5 : ℂ)) • MockTheta.FifthOrder.Fifth.M5C := by
    show ee (1 / 8 : ℂ) • Rmat ModularGroup.S = _
    rw [rf_Rmat_S, rhoS, smul_smul, rf_ee8, one_smul]
  -- the submonoid of word values
  let W : Submonoid (GL (Fin 6) ℂ) :=
    { carrier := {g | ∃ w : List STLetter,
        (g : Matrix (Fin 6) (Fin 6) ℂ) = ee (1 / 8 : ℂ) ^ (w.count STLetter.S) • wordRho w}
      mul_mem' := by
        rintro a b ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
        refine ⟨w₁ ++ w₂, ?_⟩
        rw [Units.val_mul, h₁, h₂, rf_wordRho_append, List.count_append, pow_add,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      one_mem' := ⟨[], by simp [wordRho]⟩ }
  have hgen : ({uT, uS} : Set (GL (Fin 6) ℂ)) ⊆ W := by
    rintro g (rfl | rfl)
    · exact ⟨[STLetter.T], by rw [huT]; simp [wordRho, STLetter.toRho]⟩
    · exact ⟨[STLetter.S], by
        show ee (1 / 8 : ℂ) • Rmat ModularGroup.S = _
        rw [rf_Rmat_S]; simp [wordRho, STLetter.toRho]⟩
  have hWfin : ((W : Submonoid (GL (Fin 6) ℂ)) : Set (GL (Fin 6) ℂ)).Finite := by
    refine (hZ.preimage (fun a _ b _ hab => Units.ext hab)).subset ?_
    rintro g ⟨w, hw⟩
    show (g : Matrix (Fin 6) (Fin 6) ℂ) ∈ Z
    by_cases hne : w = []
    · subst hne; left; rw [hw]; simp [wordRho]
    · right
      have hR := (R_gamma.2.1 (wordSL2Z w)).2.2 w hne rfl
      have hρ : wordRho w = wordEps w • Rmat (wordSL2Z w) := by
        rw [hR, smul_smul, rf_eps_sq, one_smul]
      refine ⟨(ee (1 / 8 : ℂ) ^ (w.count STLetter.S) * wordEps w, Rmat (wordSL2Z w)),
        ⟨?_, hRX _⟩, ?_⟩
      · show (ee (1 / 8 : ℂ) ^ (w.count STLetter.S) * wordEps w) ^ 8 = 1
        rw [mul_pow, ← pow_mul, mul_comm _ 8, pow_mul, rf_ee8_pow, one_pow, one_mul,
          show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq, rf_eps_sq, one_pow]
      · show (ee (1 / 8 : ℂ) ^ (w.count STLetter.S) * wordEps w) • Rmat (wordSL2Z w) = _
        rw [hw, hρ, smul_smul]
  have hmon : ((Submonoid.closure ({uT, uS} : Set (GL (Fin 6) ℂ)) :
      Submonoid (GL (Fin 6) ℂ)) : Set (GL (Fin 6) ℂ)).Finite :=
    hWfin.subset (Submonoid.closure_le.2 hgen)
  have hord : ∀ x ∈ ({uT, uS} : Set (GL (Fin 6) ℂ)), IsOfFinOrder x := fun x hx =>
    finite_powers.1 (hmon.subset (Submonoid.powers_le.2 (Submonoid.subset_closure hx)))
  have hcl : (Subgroup.closure ({uT, uS} : Set (GL (Fin 6) ℂ)) : Set (GL (Fin 6) ℂ)) =
      (Submonoid.closure ({uT, uS} : Set (GL (Fin 6) ℂ)) : Set (GL (Fin 6) ℂ)) :=
    congrArg (fun H : Submonoid (GL (Fin 6) ℂ) ↦ (H : Set (GL (Fin 6) ℂ)))
      (Subgroup.closure_toSubmonoid_of_isOfFinOrder hord)
  refine ⟨⟨uT, uS, huT, huS, hcl ▸ hmon⟩, ?_⟩
  -- the diagonal subgroup
  have hmulD : ∀ a b : SL(2, ℤ), (∀ j k : Fin 6, j ≠ k → Rmat a j k = 0) →
      (∀ j k : Fin 6, j ≠ k → Rmat b j k = 0) → ∀ j k : Fin 6, j ≠ k → Rmat (a * b) j k = 0 := by
    intro a b ha hb j k hjk
    rw [R_gamma.2.2.2.1, rf_offdiag ha, rf_offdiag hb, Matrix.diagonal_mul_diagonal,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ hjk, smul_zero]
  let Γs : Subgroup SL(2, ℤ) :=
    { carrier := {γ | ∀ j k : Fin 6, j ≠ k → Rmat γ j k = 0}
      mul_mem' := fun {a b} ha hb => hmulD a b ha hb
      one_mem' := fun j k hjk => by
        show Rmat 1 j k = 0
        rw [R_gamma.2.2.1, Matrix.one_apply_ne hjk]
      inv_mem' := fun {γ} hγ j k hjk => by
        have hu := rf_Rmat_unit γ
        have hinv : kappa γ γ⁻¹ • Rmat γ⁻¹ = (Rmat γ)⁻¹ := (Matrix.inv_eq_right_inv hu).symm
        rw [rf_offdiag hγ, Matrix.inv_diagonal] at hinv
        have h2 : Rmat γ⁻¹ = kappa γ γ⁻¹ • Matrix.diagonal (Ring.inverse fun i ↦ Rmat γ i i) := by
          rw [← hinv, smul_smul]
          rcases rf_kappa γ γ⁻¹ with h | h <;> rw [h] <;> norm_num
        show Rmat γ⁻¹ j k = 0
        rw [h2, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hjk, smul_zero] }
  have hle : Γ2 ≤ Γs := fun h hh j k hjk => by
    show Rmat h j k = 0
    rw [hdiag h hh, Matrix.diagonal_apply_ne _ hjk]
  refine ⟨Γs, fun γ => Iff.rfl, Subgroup.finiteIndex_of_le hle, fun j => ⟨?_, fun γ τ => ?_⟩⟩
  · refine ((hX.image (fun M : Matrix (Fin 6) (Fin 6) ℂ ↦ M j j))).subset ?_
    rintro _ ⟨γ, rfl⟩
    exact ⟨Rmat γ.1, hRX _, rfl⟩
  · have hγ : ∀ j k : Fin 6, j ≠ k → Rmat γ.1 j k = 0 := γ.2
    have h1 := congrFun ((R_gamma.2.1 γ.1).1 τ) j
    have h2 := R_gamma.2.2.2.2 γ.1 τ
    refine ⟨?_, ?_, ?_⟩
    · rw [rf_row hγ] at h1; exact h1
    · have := congrFun h2.1 j; rw [rf_row hγ] at this; exact this
    · have := congrFun h2.2 j; rw [rf_row hγ] at this; exact this

/-- **Corollary 11.5.8** (`p13:cor:six`). Each of `C₁, …, C₆` is holomorphic on `ℍ` and modular of
weight `1/2` with a finite-image multiplier on a finite-index subgroup of `SL(2, ℤ)`. -/
theorem six_forms_finite_index_cor (j : Fin 6) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ MockTheta.FifthOrder.Fifth.F5 τ j) {τ : ℂ | 0 < τ.im} ∧
    ∃ (Γ : Subgroup SL(2, ℤ)) (ε : Γ → ℂˣ),
      Γ.FiniteIndex ∧
      (Set.range ε).Finite ∧
      ∀ (γ : Γ) (τ : ℍ), slashHalf (component j) γ.1 τ = (ε γ : ℂ) * component j τ := by
  refine ⟨?_, six_forms_finite_index j⟩
  have han := MockTheta.FifthOrder.Fifth.analyticAt
  set U : Set ℂ := {τ : ℂ | 0 < τ.im}
  set D : Set ℂ := {q : ℂ | ‖q‖ < 1}
  have hq_maps : Set.MapsTo (fun τ : ℂ ↦ cexp (2 * π * I * τ)) U D := fun τ hτ ↦ by
    change 0 < τ.im at hτ
    change ‖cexp (2 * π * I * τ)‖ < 1
    rw [Complex.norm_exp]
    have hre : (2 * (π : ℂ) * I * τ).re = -2 * π * τ.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])
  have hp_maps : Set.MapsTo (fun τ : ℂ ↦ cexp (π * I * τ)) U D := fun τ hτ ↦ by
    change 0 < τ.im at hτ
    change ‖cexp (π * I * τ)‖ < 1
    rw [Complex.norm_exp]
    have hre : ((π : ℂ) * I * τ).re = -π * τ.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])
  have hnp_maps : Set.MapsTo (fun τ : ℂ ↦ -cexp (π * I * τ)) U D := fun τ hτ ↦ by
    change ‖-cexp (π * I * τ)‖ < 1
    rw [norm_neg]; exact hp_maps hτ
  have hd_q : DifferentiableOn ℂ (fun τ : ℂ ↦ cexp (2 * π * I * τ)) U :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
  have hd_p : DifferentiableOn ℂ (fun τ : ℂ ↦ cexp (π * I * τ)) U :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
  have hd_np : DifferentiableOn ℂ (fun τ : ℂ ↦ -cexp (π * I * τ)) U := hd_p.neg
  have hd_lin : ∀ c : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ cexp (2 * π * I * c * τ)) U := fun c ↦
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
  match j with
  | 0 =>
    simp_rw [F5_eval_0]
    exact ((hd_lin _).mul (han.1.comp hd_q hq_maps)).add
      (((hd_lin _).const_mul 2).mul (han.2.2.2.2.1.comp hd_q hq_maps))
  | 1 =>
    simp_rw [F5_eval_1]
    exact ((hd_lin _).mul (han.2.1.comp hd_q hq_maps)).add
      (((hd_lin _).const_mul 2).mul (han.2.2.2.2.2.1.comp hd_q hq_maps))
  | 2 =>
    simp_rw [F5_eval_2]
    exact ((hd_lin _).mul ((differentiableOn_const _).add (han.2.2.1.comp hd_p hp_maps))).add
      ((hd_lin _).mul (han.2.2.2.2.2.2.1.comp hd_np hnp_maps))
  | 3 =>
    simp_rw [F5_eval_3]
    exact ((hd_lin _).mul (han.2.2.2.1.comp hd_p hp_maps)).add
      ((hd_lin _).neg.mul (han.2.2.2.2.2.2.2.1.comp hd_np hnp_maps))
  | 4 =>
    simp_rw [F5_eval_4]
    exact ((hd_lin _).mul ((differentiableOn_const _).add (han.2.2.1.comp hd_np hnp_maps))).add
      ((hd_lin _).mul (han.2.2.2.2.2.2.1.comp hd_p hp_maps))
  | 5 =>
    simp_rw [F5_eval_5]
    exact ((hd_lin _).mul (han.2.2.2.1.comp hd_np hnp_maps)).add
      ((hd_lin _).mul (han.2.2.2.2.2.2.2.1.comp hd_p hp_maps))

end MockTheta.FifthOrderVector.Fifth
