import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.Rab
import MockTheta.SeventhOrder.Defs
import MockTheta.FifthOrder.Completion
import MockTheta.IndefiniteTheta.Orthogonal
import MockTheta.IndefiniteTheta.CharForm
import MockTheta.FifthOrder.Defs

/-!
# The modular transformations of the fifth order vectors

Chapter 6 of the TeX: The Fifth Order Mock Theta Functions.
TeX sections: §6.7 The modular transformations.

The second-characteristic shift lemma, the `T`-rule, the involution `C ∈ O_A^+(ℤ)` swapping the cone
vectors, the matrices `M₅` and `T₅`, the transformation of the theta triple `f`, the Gauss-sum `S`-law
ledger, and Zwegers' Propositions 4.10 and 4.13 (`H_{5,1}`, `H_{5,2}` are smooth on `ℍ` and transform
with weight `1/2` under `T` and `S`).

## Main declarations
* `MockTheta.FifthOrder.Fifth.b_shift` — Lemma `p5:lem:b-shift`.
* `MockTheta.FifthOrder.Fifth.T_rule` — Lemma `p5:lem:T-rule`.
* `MockTheta.FifthOrder.Fifth.C_involution` — Lemma `p5:lem:C-involution` (with `Cinv`).
* `MockTheta.FifthOrder.Fifth.M5`, `MockTheta.FifthOrder.Fifth.M5_sq` — Definition `p5:def:M5`, Lemma
  `p5:lem:M5-squared`.
* `MockTheta.FifthOrder.Fifth.f_triple`, `MockTheta.FifthOrder.Fifth.eta_gamma_half` — Lemma `p5:lem:f-triple`.
* `MockTheta.FifthOrder.Fifth.S_ledger` — Lemma `p5:lem:slaw-ledger`.
* `MockTheta.FifthOrder.Fifth.prop410` — Proposition `p5:prop:410` (Zwegers Prop. 4.10).
* `MockTheta.FifthOrder.Fifth.prop413` — Proposition `p5:prop:413` (Zwegers Prop. 4.13).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.7.1`, `6.7.2`, `6.7.3`,
`6.7.4`, `6.7.5`, `6.7.6`, `6.7.7`, `6.7.8`, `6.7.9`.

`eta_gamma_half` is the `η`-law for the non-generator `γ = !![1, -1; 2, -1]` behind the middle entry of
`f_triple`'s `S`-law; the TeX derives that entry from `p5:lem:Psi2-Phi2-eval`(5) instead. In
`prop410` and `prop413`, `H_{5,i}` is shown to be `C^∞` on `ℍ`; real-analyticity is not claimed.
-/

namespace MockTheta.FifthOrder.Fifth

open Complex Real Filter Topology Matrix
open scoped ContDiff MatrixGroups
open MockTheta.LerchSums (sqrtBranch casimirHalf)
open MockTheta.SeventhOrder (zeta)
open MockTheta.IndefiniteTheta (quadForm bilinForm indefTheta indefWeight indefWeightSingle)

/-! ### Transformation matrices `M₅` and `T₅` (`p5:def:M5`, `p5:prop:410`) -/

/-- **Definition `p5:def:M5`**. The real `6 × 6` matrix `M₅` with `s₁ = sin(π/5)` and
`s₂ = sin(2π/5)`, satisfying `(2 / √5 · M₅)² = I₆`. -/
noncomputable def M5 : Matrix (Fin 6) (Fin 6) ℝ :=
  let s1 : ℝ := Real.sin (π / 5)
  let s2 : ℝ := Real.sin (2 * π / 5)
  let r2 : ℝ := Real.sqrt 2
  !![0, 0, r2 * s1, r2 * s2, 0, 0;
     0, 0, r2 * s2, -r2 * s1, 0, 0;
     s1 / r2, s2 / r2, 0, 0, 0, 0;
     s2 / r2, -s1 / r2, 0, 0, 0, 0;
     0, 0, 0, 0, s2, s1;
     0, 0, 0, 0, s1, -s2]

/-- Complexified `M₅` acting on `ℂ⁶`. -/
noncomputable def M5C : Matrix (Fin 6) (Fin 6) ℂ :=
  M5.map Complex.ofReal

/-- The `6 × 6` `T`-multiplier matrix of Propositions 6.7.8 and 6.7.9 (`p5:prop:410`). -/
noncomputable def T5 : Matrix (Fin 6) (Fin 6) ℂ :=
  !![zeta 60 ^ (-1 : ℤ), 0, 0, 0, 0, 0;
     0, zeta 60 ^ (11 : ℤ), 0, 0, 0, 0;
     0, 0, 0, 0, zeta 240 ^ (-1 : ℤ), 0;
     0, 0, 0, 0, 0, zeta 240 ^ (71 : ℤ);
     0, 0, zeta 240 ^ (-1 : ℤ), 0, 0, 0;
     0, 0, 0, zeta 240 ^ (71 : ℤ), 0, 0]

/-! ### Row 6.7.1: Second-characteristic shift (`p5:lem:b-shift`) -/

private lemma B5_add_right' (i : Fin 2) (x y z : Fin 2 → ℝ) :
    B5 i x (y + z) = B5 i x y + B5 i x z := by
  unfold B5 bilinForm; rw [mulVec_add, dotProduct_add]

private lemma B5_add_left' (i : Fin 2) (x y z : Fin 2 → ℝ) :
    B5 i (x + y) z = B5 i x z + B5 i y z := by
  unfold B5 bilinForm; rw [add_dotProduct]

private lemma B5_int_dual (i : Fin 2) {μ : Fin 2 → ℝ}
    (hμ : ∃ z : Fin 2 → ℤ, (matOf i).map (Int.cast : ℤ → ℝ) *ᵥ μ = fun k ↦ (z k : ℝ))
    (n : Fin 2 → ℤ) : ∃ m : ℤ, B5 i (fun k ↦ (n k : ℝ)) μ = m := by
  obtain ⟨z, hz⟩ := hμ
  refine ⟨∑ k, n k * z k, ?_⟩
  simp only [B5, bilinForm, hz, dotProduct]; push_cast; rfl

private lemma cexp_int (m : ℤ) : cexp (2 * π * I * (m : ℂ)) = 1 := by
  rw [show 2 * π * I * (m : ℂ) = m * (2 * π * I) by ring]; exact Complex.exp_int_mul_two_pi_mul_I m

/-- The exponential factor of a term after shifting the second characteristic by a dual vector. -/
private lemma term_shift (i : Fin 2) {μ : Fin 2 → ℝ}
    (hμ : ∃ z : Fin 2 → ℤ, (matOf i).map (Int.cast : ℤ → ℝ) *ᵥ μ = fun k ↦ (z k : ℝ))
    (a b : Fin 2 → ℝ) (n : Fin 2 → ℤ) (X : ℂ) :
    cexp (X + 2 * π * I * (B5 i (a + fun k ↦ (n k : ℝ)) (b + μ) : ℂ)) =
      cexp (2 * π * I * (B5 i a μ : ℂ)) *
        cexp (X + 2 * π * I * (B5 i (a + fun k ↦ (n k : ℝ)) b : ℂ)) := by
  obtain ⟨m, hm⟩ := B5_int_dual i hμ n
  rw [B5_add_right' i (a + fun k ↦ (n k : ℝ)) b μ, B5_add_left' i a _ μ, hm, ← Complex.exp_add]
  have : X + 2 * π * I * ((B5 i (a + fun k ↦ (n k : ℝ)) b + (B5 i a μ + m) : ℝ) : ℂ) =
      (2 * π * I * (B5 i a μ : ℂ) + (X + 2 * π * I * (B5 i (a + fun k ↦ (n k : ℝ)) b : ℂ))) +
        2 * π * I * (m : ℂ) := by push_cast; ring
  rw [this, Complex.exp_add, cexp_int, mul_one]

/-- **Lemma 6.7.1** (`p5:lem:b-shift`). For `A ∈ {A₁, A₂}` and `μ ∈ ℝ²` with `A μ ∈ ℤ²`,
`ϑ_{a, b + μ}(τ) = e^{2πi B(a, μ)} ϑ_{a, b}(τ)` and
`Θ_{a, b + μ}(τ) = e^{2πi B(a, μ)} Θ_{a, b}(τ)` for all `a, b ∈ ℝ²` and `τ ∈ ℍ`. -/
theorem b_shift (i : Fin 2) {μ : Fin 2 → ℝ}
    (hμ : ∃ z : Fin 2 → ℤ, (matOf i).map (Int.cast : ℤ → ℝ) *ᵥ μ = fun k ↦ (z k : ℝ))
    (a b : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i a (b + μ) τ = cexp (2 * π * I * (B5 i a μ : ℂ)) * vth5 i a b τ ∧
    ThetaSgn i a (b + μ) τ = cexp (2 * π * I * (B5 i a μ : ℂ)) * ThetaSgn i a b τ := by
  constructor
  · unfold vth5 indefTheta
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have := term_shift i hμ a b n
      (2 * π * I * (quadForm (matOf i) (a + fun k ↦ (n k : ℝ)) : ℂ) * τ)
    simp only [B5] at this ⊢
    rw [this]; ring
  · unfold ThetaSgn ThetaSgnTerm
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only
    rw [term_shift i hμ a b n]; ring

/-! ### Row 6.7.2: The `T`-rule (`p5:lem:T-rule`) -/

/-- The second diagonal entry of `-A_i` (`2` for `A₁`, `3` for `A₂`). -/
private def d5 : Fin 2 → ℝ
  | 0 => 2
  | 1 => 3

private lemma B5_coord (i : Fin 2) (x y : Fin 2 → ℝ) :
    B5 i x y = 5 * x 0 * y 0 - d5 i * x 1 * y 1 := by
  fin_cases i <;> simp [B5, bilinForm, matOf, A1, A2, d5, mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

private lemma Q5_coord (i : Fin 2) (x : Fin 2 → ℝ) :
    Q5 i x = (5 * x 0 ^ 2 - d5 i * x 1 ^ 2) / 2 := by
  fin_cases i <;> simp [Q5, quadForm, matOf, A1, A2, d5, mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

private lemma indefWeight_add_one (A : Matrix (Fin 2) (Fin 2) ℤ) (c₁ c₂ ν : Fin 2 → ℝ) (τ : ℂ) :
    indefWeight A c₁ c₂ ν (τ + 1) = indefWeight A c₁ c₂ ν τ := by
  simp only [indefWeight, indefWeightSingle, Complex.add_im, Complex.one_im, add_zero]

private lemma term_T (i : Fin 2) (a b δ : Fin 2 → ℝ) (n : Fin 2 → ℤ) (m : ℤ)
    (hm : B5 i (fun k ↦ (n k : ℝ)) δ =
      B5 i a (fun k ↦ (n k : ℝ)) + Q5 i (fun k ↦ (n k : ℝ)) + m) (τ : ℂ) :
    cexp (2 * π * I * (Q5 i (a + fun k ↦ (n k : ℝ)) : ℂ) * (τ + 1) +
        2 * π * I * (B5 i (a + fun k ↦ (n k : ℝ)) b : ℂ)) =
      cexp (2 * π * I * ((Q5 i a - B5 i a δ : ℝ) : ℂ)) *
        cexp (2 * π * I * (Q5 i (a + fun k ↦ (n k : ℝ)) : ℂ) * τ +
          2 * π * I * (B5 i (a + fun k ↦ (n k : ℝ)) (b + δ) : ℂ)) := by
  rw [← Complex.exp_add]
  have hQ : Q5 i (a + fun k ↦ (n k : ℝ)) =
      Q5 i a + B5 i a (fun k ↦ (n k : ℝ)) + Q5 i (fun k ↦ (n k : ℝ)) := by
    simp only [Q5_coord, B5_coord, Pi.add_apply]; ring
  have hB : B5 i (a + fun k ↦ (n k : ℝ)) (b + δ) =
      B5 i (a + fun k ↦ (n k : ℝ)) b + B5 i a δ + B5 i (fun k ↦ (n k : ℝ)) δ := by
    simp only [B5_coord, Pi.add_apply]; ring
  rw [hB, hm, hQ]
  have : 2 * π * I * ((Q5 i a + B5 i a (fun k ↦ (n k : ℝ)) + Q5 i (fun k ↦ (n k : ℝ)) : ℝ) : ℂ) *
        (τ + 1) + 2 * π * I * (B5 i (a + fun k ↦ (n k : ℝ)) b : ℂ) =
      (2 * π * I * ((Q5 i a - B5 i a δ : ℝ) : ℂ) +
        (2 * π * I * ((Q5 i a + B5 i a (fun k ↦ (n k : ℝ)) + Q5 i (fun k ↦ (n k : ℝ)) : ℝ) : ℂ) *
          τ + 2 * π * I * ((B5 i (a + fun k ↦ (n k : ℝ)) b + B5 i a δ +
            (B5 i a (fun k ↦ (n k : ℝ)) + Q5 i (fun k ↦ (n k : ℝ)) + m) : ℝ) : ℂ))) +
        2 * π * I * ((-m : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.exp_add _ (2 * π * I * ((-m : ℤ) : ℂ)), cexp_int, mul_one]

/-- **Lemma 6.7.2** (`p5:lem:T-rule`). For `A ∈ {A₁, A₂}` and `δ ∈ ℝ²` with
`B(n, δ) ≡ B(a, n) + Q(n) (mod 1)` for all `n ∈ ℤ²` (`(7.1)`),
`ϑ_{a,b}(τ + 1) = e^{2πi [Q(a) - B(a, δ)]} ϑ_{a, b + δ}(τ)`, and the same for `Θ`.
`(7.1)` is solved by `δ = a + (1/10, 0)` for `A₁` and `δ = a + (1/10, -1/6)` for `A₂`. -/
theorem T_rule :
    (∀ (i : Fin 2) (a b δ : Fin 2 → ℝ),
      (∀ n : Fin 2 → ℤ, ∃ m : ℤ,
        B5 i (fun k ↦ (n k : ℝ)) δ =
          B5 i a (fun k ↦ (n k : ℝ)) + Q5 i (fun k ↦ (n k : ℝ)) + m) →
      ∀ {τ : ℂ}, 0 < τ.im →
        vth5 i a b (τ + 1) =
            cexp (2 * π * I * ((Q5 i a - B5 i a δ : ℝ) : ℂ)) * vth5 i a (b + δ) τ ∧
          ThetaSgn i a b (τ + 1) =
            cexp (2 * π * I * ((Q5 i a - B5 i a δ : ℝ) : ℂ)) * ThetaSgn i a (b + δ) τ) ∧
    (∀ (a : Fin 2 → ℝ) (n : Fin 2 → ℤ), ∃ m : ℤ,
      B5 0 (fun k ↦ (n k : ℝ)) (a + ![1 / 10, 0]) =
        B5 0 a (fun k ↦ (n k : ℝ)) + Q5 0 (fun k ↦ (n k : ℝ)) + m) ∧
    (∀ (a : Fin 2 → ℝ) (n : Fin 2 → ℤ), ∃ m : ℤ,
      B5 1 (fun k ↦ (n k : ℝ)) (a + ![1 / 10, -(1 / 6)]) =
        B5 1 a (fun k ↦ (n k : ℝ)) + Q5 1 (fun k ↦ (n k : ℝ)) + m) := by
  refine ⟨fun i a b δ hδ τ _ ↦ ⟨?_, ?_⟩, fun a n ↦ ?_, fun a n ↦ ?_⟩
  · unfold vth5 indefTheta
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := hδ n
    have := term_T i a b δ n m hm τ
    simp only [Q5, B5] at this ⊢
    rw [indefWeight_add_one, this]; ring
  · unfold ThetaSgn ThetaSgnTerm
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := hδ n
    simp only
    rw [term_T i a b δ n m hm τ]; ring
  · obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n 0 - 1)
    refine ⟨-2 * n 0 ^ 2 - k + n 1 ^ 2, ?_⟩
    have hk' : ((n 0 : ℝ) - 1) * n 0 = k + k := by exact_mod_cast (by simpa using hk)
    simp only [B5_coord, Q5_coord, d5, Pi.add_apply]
    simp
    linear_combination (-1 / 2 : ℝ) * hk'
  · obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n 1)
    obtain ⟨k', hk'⟩ := Int.even_mul_succ_self (n 0 - 1)
    refine ⟨-2 * n 0 ^ 2 - k' + k + n 1 ^ 2, ?_⟩
    have h1 : ((n 1 : ℝ)) * (n 1 + 1) = k + k := by exact_mod_cast hk
    have h2 : ((n 0 : ℝ) - 1) * n 0 = k' + k' := by exact_mod_cast (by simpa using hk')
    simp only [B5_coord, Q5_coord, d5, Pi.add_apply]
    simp
    linear_combination (-1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * h1

/-! ### Row 6.7.3: The involution `C` (`p5:lem:C-involution`) -/

/-- The involution `C = diag(-1, 1)` (`p5:lem:C-involution`). -/
def Cinv : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 0; 0, 1]

private lemma CR_mulVec (x : Fin 2 → ℝ) :
    Cinv.map (Int.cast : ℤ → ℝ) *ᵥ x = ![-x 0, x 1] := by
  ext k; fin_cases k <;> simp [Cinv, mulVec, dotProduct, Fin.sum_univ_two]

/-- `n ↦ C n` on `ℤ²`. -/
private def Ceq : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun n := ![-n 0, n 1]
  invFun n := ![-n 0, n 1]
  left_inv n := by ext k; fin_cases k <;> simp
  right_inv n := by ext k; fin_cases k <;> simp

private lemma weight_swap (i : Fin 2) (ν : Fin 2 → ℝ) (τ : ℂ) :
    indefWeight (matOf i) (cVec2 i) (cVec1 i) ![-ν 0, ν 1] τ =
      indefWeight (matOf i) (cVec1 i) (cVec2 i) ν τ := by
  have hQ : quadForm (matOf i) (cVec2 i) = quadForm (matOf i) (cVec1 i) := by
    change Q5 i _ = Q5 i _
    fin_cases i <;> simp [Q5_coord, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2]
  have hB1 : bilinForm (matOf i) (cVec2 i) ![-ν 0, ν 1] = bilinForm (matOf i) (cVec1 i) ν := by
    change B5 i _ _ = B5 i _ _
    fin_cases i <;> simp [B5_coord, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2]
  have hB2 : bilinForm (matOf i) (cVec1 i) ![-ν 0, ν 1] = bilinForm (matOf i) (cVec2 i) ν := by
    change B5 i _ _ = B5 i _ _
    fin_cases i <;> simp [B5_coord, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2]
  unfold indefWeight indefWeightSingle
  rw [hQ, hB1, hB2]

private lemma theta_swap (i : Fin 2) (a b : Fin 2 → ℝ) (τ : ℂ) :
    indefTheta (matOf i) (cVec2 i) (cVec1 i) a b τ = -indefTheta (matOf i) (cVec1 i) (cVec2 i) a b τ := by
  unfold indefTheta indefWeight
  rw [← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  ring

/-- **Lemma 6.7.3** (`p5:lem:C-involution`). For both `A₁` and `A₂`: `C ∈ O_A^+(ℤ)` (with the cone
`C_Q` containing `c₁`), `C c₁ = c₂`, `C c₂ = c₁`, and
`ϑ^{c₁,c₂}_{a,b} = ϑ^{c₂,c₁}_{Ca,Cb} = -ϑ^{c₁,c₂}_{Ca,Cb}` for all `a, b ∈ ℝ²`, `τ ∈ ℍ`. -/
theorem C_involution (i : Fin 2) :
    let CR : Matrix (Fin 2) (Fin 2) ℝ := Cinv.map (Int.cast : ℤ → ℝ)
    Cinv ∈ MockTheta.IndefiniteTheta.OAplusZ (matOf i) (cVec1 i) ∧
    CR *ᵥ cVec1 i = cVec2 i ∧ CR *ᵥ cVec2 i = cVec1 i ∧
    ∀ (a b : Fin 2 → ℝ) {τ : ℂ}, 0 < τ.im →
      vth5 i a b τ =
          MockTheta.IndefiniteTheta.indefTheta (matOf i) (cVec2 i) (cVec1 i) (CR *ᵥ a) (CR *ᵥ b) τ ∧
        vth5 i a b τ = -vth5 i (CR *ᵥ a) (CR *ᵥ b) τ := by
  intro CR
  have hfirst : ∀ (a b : Fin 2 → ℝ) (τ : ℂ), vth5 i a b τ =
      indefTheta (matOf i) (cVec2 i) (cVec1 i) (CR *ᵥ a) (CR *ᵥ b) τ := by
    intro a b τ
    simp only [CR, CR_mulVec]
    unfold vth5 indefTheta
    conv_rhs => rw [← Ceq.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hv : (![-a 0, a 1] + fun k ↦ ((Ceq n k : ℤ) : ℝ)) =
        ![-(a + fun k ↦ (n k : ℝ)) 0, (a + fun k ↦ (n k : ℝ)) 1] := by
      ext k; fin_cases k <;> simp [Ceq] <;> ring
    have hq : ∀ ν : Fin 2 → ℝ, quadForm (matOf i) ![-ν 0, ν 1] = quadForm (matOf i) ν := by
      intro ν; change Q5 i _ = Q5 i _; simp only [Q5_coord]; simp
    have hb : ∀ ν : Fin 2 → ℝ, bilinForm (matOf i) ![-ν 0, ν 1] ![-b 0, b 1] =
        bilinForm (matOf i) ν b := by
      intro ν; change B5 i _ _ = B5 i _ _; simp only [B5_coord]; simp
    rw [hv, weight_swap, hq, hb]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, fun a b τ _ ↦ ⟨hfirst a b τ, ?_⟩⟩
  · rw [show Cinv.det = -1 by decide]; exact isUnit_one.neg
  · refine ⟨?_, ?_⟩
    · rw [show (Cinv.map (Int.cast : ℤ → ℝ)).det = -1 by
        simp [Cinv, det_fin_two]]
      exact isUnit_one.neg
    · fin_cases i <;> (ext j k; fin_cases j <;> fin_cases k <;>
        simp [Cinv, matOf, A1, A2, Matrix.mul_apply, Fin.sum_univ_two])
  · intro c hc
    obtain ⟨hQc, -⟩ := hc
    change Q5 i c < 0 at hQc
    change B5 i _ c < 0
    rw [CR_mulVec, B5_coord]
    rw [Q5_coord] at hQc
    have hd : (0 : ℝ) < d5 i := by fin_cases i <;> simp [d5]
    simp
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), mul_pos hd (show (0:ℝ) < c 1 ^ 2 by
      rcases (sq_nonneg (c 1)).lt_or_eq with h | h
      · exact h
      · nlinarith [sq_nonneg (c 0)])]
  · fin_cases i <;> (rw [CR_mulVec]; ext k; fin_cases k <;> simp [cVec1, cVec2, c1_1, c1_2, c2_1, c2_2])
  · fin_cases i <;> (rw [CR_mulVec]; ext k; fin_cases k <;> simp [cVec1, cVec2, c1_1, c1_2, c2_1, c2_2])
  · rw [hfirst a b τ, theta_swap]; rfl

/-! ### Row 6.7.4 (`p5:def:M5`): `M5` and `M5C` are declared above. -/

/-! ### Row 6.7.5: `M₅² = (5/4) I` (`p5:lem:M5-squared`) -/

private lemma sin_sq_add_sin_sq : Real.sin (π / 5) ^ 2 + Real.sin (2 * π / 5) ^ 2 = 5 / 4 := by
  have h := Real.quadratic_root_cos_pi_div_five
  have h2 : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h2, Real.sin_two_mul]
  have hs := Real.sin_sq_add_cos_sq (π / 5)
  set c := Real.cos (π / 5)
  set s := Real.sin (π / 5)
  linear_combination (-c ^ 2 - c / 2 + 1 / 4) * h + (1 + 4 * c ^ 2) * hs

/-- **Lemma 6.7.5** (`p5:lem:M5-squared`). `s₁² + s₂² = 5/4` (`s₁ = sin(π/5)`, `s₂ = sin(2π/5)`),
`M₅² = (5/4) I₆`, i.e. `((2/√5) M₅)² = I₆`. -/
theorem M5_sq :
    Real.sin (π / 5) ^ 2 + Real.sin (2 * π / 5) ^ 2 = 5 / 4 ∧
    M5 * M5 = (5 / 4 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) ∧
    ((2 / Real.sqrt 5) • M5) * ((2 / Real.sqrt 5) • M5) = (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  have hss := sin_sq_add_sin_sq
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hM : M5 * M5 = (5 / 4 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M5, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp <;> ring_nf at hss ⊢ <;> linarith
  refine ⟨hss, hM, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, smul_smul]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have : 2 / Real.sqrt 5 * (2 / Real.sqrt 5) * (5 / 4) = 1 := by
    field_simp; linarith
  rw [this, one_smul]

/-! ### Row 6.7.6: The `η`-triple (`p5:lem:f-triple`) -/

/-- `f(τ) = (η(τ/2), η((τ+1)/2), η(2τ))ᵀ` (`p5:lem:f-triple`), with `η = MockTheta.LerchSums.eta`. -/
noncomputable def fTriple (τ : ℂ) : Fin 3 → ℂ :=
  ![LerchSums.eta (τ / 2), LerchSums.eta ((τ + 1) / 2), LerchSums.eta (2 * τ)]

/-- The non-generator `γ = !![1, -1; 2, -1] ∈ SL(2, ℤ)` (`det γ = 1`), with
`γ · ((τ + 1)/2) = (-1/τ + 1)/2`. -/
def gammaHalf : SL(2, ℤ) :=
  ⟨!![1, -1; 2, -1], by decide⟩

/-- For `Im z > 0`, `v = √(-iz)` satisfies `|Im v| < Re v`. -/
private lemma sqrt_negI_sector {z : ℂ} (hz : 0 < z.im) :
    |(sqrtBranch (-I * z)).im| < (sqrtBranch (-I * z)).re := by
  have h : sqrtBranch (-I * z) = cexp (-(π * I / 4)) * sqrtBranch z :=
    (MockTheta.LerchSums.sqrt_neg_I_mul ⟨z, hz⟩).1
  have hxy : 0 < (sqrtBranch z).re ∧ 0 < (sqrtBranch z).im :=
    MockTheta.LerchSums.sqrtBranch_re_im_pos ⟨z, hz⟩
  obtain ⟨hx, hy⟩ := hxy
  rw [h]
  set s := sqrtBranch z
  have he : cexp (-(π * I / 4)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
    rw [show -((π : ℂ) * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast; ring
  rw [he]
  have hr : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub]
  rw [abs_lt]; constructor <;> nlinarith

private lemma re_mul_pos_of_sector {a b : ℂ} (ha : |a.im| < a.re) (hb : |b.im| < b.re) :
    0 < (a * b).re := by
  rw [Complex.mul_re]
  have h1 : |a.im * b.im| < a.re * b.re := by
    rw [abs_mul]
    exact mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)
  have := neg_abs_le (a.im * b.im)
  have := le_abs_self (a.im * b.im)
  linarith

/-- **Lemma 6.7.6**, the `η`-law for `γ = !![1, -1; 2, -1]` (used for the middle entry of
`f_triple`). For `w ∈ ℍ`: `γ w = (w - 1)/(2w - 1)` and
`η(γ w) = ζ₈⁻¹ √(2w - 1) η(w)` (principal root), i.e. the multiplier is
`v(γ, w) = ζ₈⁻¹`; in the variable `τ = 2w - 1 ∈ ℍ`,
`η((-1/τ + 1)/2) = √(-iτ) η((τ + 1)/2)`. -/
theorem eta_gamma_half {w : ℂ} (hw : 0 < w.im) :
    LerchSums.eta ((w - 1) / (2 * w - 1)) = zeta 8 ^ (-1 : ℤ) * sqrtBranch (2 * w - 1) * LerchSums.eta w ∧
    LerchSums.etaMultiplier gammaHalf w = zeta 8 ^ (-1 : ℤ) ∧
    LerchSums.eta ((-1 / (2 * w - 1) + 1) / 2) = sqrtBranch (-I * (2 * w - 1)) * LerchSums.eta w := by
  set u := w - 1 with hu
  have hu0 : 0 < u.im := by simpa [hu] using hw
  have hune : u ≠ 0 := fun h ↦ by rw [h] at hu0; simp at hu0
  set s := -1 / u with hs
  have hs0 : 0 < s.im := by
    rw [hs, show (-1 / u).im = u.im / Complex.normSq u by simp [Complex.div_im]; ring]
    exact div_pos hu0 (Complex.normSq_pos.2 hune)
  set X := s - 2 with hX
  have hX0 : 0 < X.im := by simpa [hX] using hs0
  have hXne : X ≠ 0 := fun h ↦ by rw [h] at hX0; simp at hX0
  have h2w : 2 * w - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hXeq : X = -(2 * w - 1) / (w - 1) := by
    rw [hX, hs, hu]
    have hw1 : w - 1 ≠ 0 := hune
    field_simp
    ring
  have hγ : (w - 1) / (2 * w - 1) = -1 / X := by
    rw [hXeq]
    have hw1 : w - 1 ≠ 0 := hune
    rw [neg_div, one_div_div, div_neg, neg_neg]
  set E := cexp (π * I / 12) with hE
  have hEne : E ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨-, hS1⟩ := MockTheta.LerchSums.eta_T_and_S X hX0
  obtain ⟨hT1, -⟩ := MockTheta.LerchSums.eta_T_and_S X hX0
  obtain ⟨hT2, -⟩ := MockTheta.LerchSums.eta_T_and_S (X + 1) (by simpa using hX0)
  obtain ⟨-, hS2⟩ := MockTheta.LerchSums.eta_T_and_S u hu0
  obtain ⟨hT3, -⟩ := MockTheta.LerchSums.eta_T_and_S u hu0
  have hX2 : X + 1 + 1 = s := by rw [hX]; ring
  have hu1 : u + 1 = w := by rw [hu]; ring
  rw [hX2] at hT2
  rw [hu1] at hT3
  rw [← hs] at hS2
  set sX := sqrtBranch (-I * X)
  set su := sqrtBranch (-I * u)
  have hsq : sqrtBranch (2 * w - 1) = sX * su := by
    refine MockTheta.LerchSums.sqrtBranch_eq_of_sq (re_mul_pos_of_sector (sqrt_negI_sector hX0)
      (sqrt_negI_sector hu0)) ?_
    rw [mul_pow, MockTheta.LerchSums.sqrtBranch_sq, MockTheta.LerchSums.sqrtBranch_sq, hXeq, hu]
    have hI : ∀ a b : ℂ, (-I * a) * (-I * b) = -(a * b) := by
      intro a b; ring_nf; rw [Complex.I_sq]; ring
    rw [hI]
    have hw1 : w - 1 ≠ 0 := hune
    field_simp
  have hz8 : zeta 8 ^ (-1 : ℤ) * E ^ 3 = 1 := by
    rw [hE, ← Complex.exp_nat_mul, _root_.zpow_neg_one, MockTheta.SeventhOrder.zeta, ← Complex.exp_neg,
      ← Complex.exp_add]
    convert Complex.exp_zero using 2; push_cast; field_simp; ring
  have h1 : LerchSums.eta ((w - 1) / (2 * w - 1)) =
      zeta 8 ^ (-1 : ℤ) * sqrtBranch (2 * w - 1) * LerchSums.eta w := by
    rw [hγ, hS1, hsq, hT3]
    have hηX : LerchSums.eta X = su * LerchSums.eta u / E ^ 2 := by
      field_simp; rw [← hS2, hT2, hT1]; ring
    rw [hηX]
    simp only [_root_.zpow_neg_one] at hz8 ⊢
    field_simp
    linear_combination (-(sX * su * LerchSums.eta u)) * hz8
  refine ⟨h1, ?_, ?_⟩
  · unfold LerchSums.etaMultiplier
    have hg : ((gammaHalf 0 0 : ℤ) : ℂ) = 1 ∧ ((gammaHalf 0 1 : ℤ) : ℂ) = -1 ∧
        ((gammaHalf 1 0 : ℤ) : ℂ) = 2 ∧ ((gammaHalf 1 1 : ℤ) : ℂ) = -1 := by
      simp [gammaHalf]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, h1]
    have hηw : LerchSums.eta w ≠ 0 := LerchSums.eta_ne_zero w hw
    have hsq0 : sqrtBranch (2 * w - 1) ≠ 0 := LerchSums.sqrtBranch_ne_zero h2w
    field_simp
  · have e : (-1 / (2 * w - 1) + 1) / 2 = (w - 1) / (2 * w - 1) := by field_simp; ring
    have hz : 0 < (2 * w - 1).im := by simp; linarith
    have hsq2 : sqrtBranch (-I * (2 * w - 1)) = cexp (-(π * I / 4)) * sqrtBranch (2 * w - 1) :=
      (MockTheta.LerchSums.sqrt_neg_I_mul ⟨2 * w - 1, hz⟩).1
    rw [e, h1, hsq2]
    congr 2
    rw [_root_.zpow_neg_one, MockTheta.SeventhOrder.zeta, ← Complex.exp_neg]; congr 1; push_cast; ring

private lemma sqrt_negI_scale {τ : ℂ} (hτ : 0 < τ.im) {c : ℝ} (hc : 0 < c) :
    sqrtBranch (-I * ((c : ℂ) * τ)) = (Real.sqrt c : ℂ) * sqrtBranch (-I * τ) := by
  refine MockTheta.LerchSums.sqrtBranch_eq_of_sq ?_ ?_
  · have h := sqrt_negI_sector hτ
    have : 0 < (sqrtBranch (-I * τ)).re := lt_of_le_of_lt (abs_nonneg _) h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (Real.sqrt_pos.2 hc) this
  · rw [mul_pow, MockTheta.LerchSums.sqrtBranch_sq, ← Complex.ofReal_pow, Real.sq_sqrt hc.le]; ring

/-- **Lemma 6.7.6** (`p5:lem:f-triple`). For `τ ∈ ℍ`,
`f(τ + 1) = [[0, 1, 0], [ζ₂₄, 0, 0], [0, 0, ζ₁₂]] f(τ)` and
`f(-1/τ) = √(-iτ) [[0, 0, √2], [0, 1, 0], [1/√2, 0, 0]] f(τ)`. -/
theorem f_triple {τ : ℂ} (hτ : 0 < τ.im) :
    fTriple (τ + 1) = !![0, 1, 0; zeta 24, 0, 0; 0, 0, zeta 12] *ᵥ fTriple τ ∧
    fTriple (-1 / τ) =
      sqrtBranch (-I * τ) •
        (!![0, 0, (Real.sqrt 2 : ℂ); 0, 1, 0; (1 / Real.sqrt 2 : ℝ), 0, 0] *ᵥ fTriple τ) := by
  have hτ2 : 0 < (τ / 2).im := by simp; linarith
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hz24 : zeta 24 = cexp (π * I / 12) := by
    unfold MockTheta.SeventhOrder.zeta; congr 1; push_cast; ring
  have hz12 : zeta 12 = cexp (π * I / 12) * cexp (π * I / 12) := by
    unfold MockTheta.SeventhOrder.zeta; rw [← Complex.exp_add]; congr 1; push_cast; ring
  constructor
  · ext k; fin_cases k <;>
      simp [fTriple]
    · rw [show (τ + 1 + 1) / 2 = τ / 2 + 1 by ring, (MockTheta.LerchSums.eta_T_and_S _ hτ2).1, hz24, mul_comm]
    · rw [show 2 * (τ + 1) = 2 * τ + 1 + 1 by ring,
        (MockTheta.LerchSums.eta_T_and_S _ (by simpa using h2τ)).1,
        (MockTheta.LerchSums.eta_T_and_S _ h2τ).1, hz12]; ring
  · ext k; fin_cases k <;>
      simp [fTriple]
    · rw [show -1 / τ / 2 = -1 / (2 * τ) by field_simp, (MockTheta.LerchSums.eta_T_and_S _ h2τ).2]
      have := sqrt_negI_scale hτ (c := 2) two_pos
      push_cast at this
      rw [this, neg_mul]; ring
    · have h := (eta_gamma_half (w := (τ + 1) / 2) (by simpa using hτ2)).2.2
      rw [show 2 * ((τ + 1) / 2) - 1 = τ by ring] at h
      rw [h, neg_mul]
    · rw [show 2 * (-1 / τ) = -1 / (τ / 2) by field_simp, (MockTheta.LerchSums.eta_T_and_S _ hτ2).2]
      have := sqrt_negI_scale hτ (c := 1 / 2) (by norm_num)
      rw [show ((1 / 2 : ℝ) : ℂ) * τ = τ / 2 by push_cast; ring] at this
      rw [this, one_div, Real.sqrt_inv, neg_mul]
      push_cast; ring

/-! ### Row 6.7.7: Gauss-sum ledger for the `S`-law (`p5:lem:slaw-ledger`) -/

/-- Second denominator `d' = 2` for `A₁` (`i = 0`) and `d' = 3` for `A₂` (`i = 1`),
so `|det A_i| = 5 d'` (`10` resp. `15`). -/
def detSecond : Fin 2 → ℕ
  | 0 => 2
  | 1 => 3

/-- Representative `(p₀ / 5, p₁ / d')` of a class in `A_i⁻¹ ℤ² / ℤ²`. -/
noncomputable def discRep (i : Fin 2) (p : Fin 5 × Fin (detSecond i)) : Fin 2 → ℝ :=
  ![(p.1.1 : ℝ) / 5, (p.2.1 : ℝ) / (detSecond i : ℝ)]

/-- Explicit reduction table for the `150` pairs `(b_j + p, -a_j)` of Lemma 6.7.7(ii)
(`p5:lem:slaw-ledger`): `some (k, c)` records the `88` contributing pairs (`40` for `A₁`, `48` for
`A₂`) with target component `k : Fin 6` and exact root-of-unity coefficient `c = σ(g) e(B(a_k, μ))`
from the first two tables of `p5:lem:slaw-ledger`; `none` records the `62` pairs (`20` for `A₁`,
`42` for `A₂`) that vanish by rule `(V)`. -/
noncomputable def SLedgerEntry (i : Fin 2) (j : Fin 6) (p : Fin 5 × Fin (detSecond i)) :
    Option (Fin 6 × ℂ) :=
  match i.1, j.1, p.1.1, p.2.1 with
  -- Family A₁ (i = 0): 40 contributing pairs; remaining 20 vanish by rule (V)
  -- j = 1 (index 0): vanish (0,0), (0,1)
  | 0, 0, 1, 0 => some (2, zeta 10 ^ (-1 : ℤ))
  | 0, 0, 1, 1 => some (2, zeta 10 ^ (-1 : ℤ))
  | 0, 0, 4, 0 => some (2, -zeta 10)
  | 0, 0, 4, 1 => some (2, -zeta 10)
  | 0, 0, 2, 0 => some (3, zeta 5 ^ (-1 : ℤ))
  | 0, 0, 2, 1 => some (3, zeta 5 ^ (-1 : ℤ))
  | 0, 0, 3, 0 => some (3, -zeta 5)
  | 0, 0, 3, 1 => some (3, -zeta 5)
  -- j = 2 (index 1): vanish (0,0), (0,1)
  | 0, 1, 1, 0 => some (2, zeta 10 ^ (-3 : ℤ))
  | 0, 1, 1, 1 => some (2, zeta 10 ^ (-3 : ℤ))
  | 0, 1, 4, 0 => some (2, -(zeta 10 ^ (3 : ℤ)))
  | 0, 1, 4, 1 => some (2, -(zeta 10 ^ (3 : ℤ)))
  | 0, 1, 2, 0 => some (3, zeta 5 ^ (2 : ℤ))
  | 0, 1, 2, 1 => some (3, zeta 5 ^ (2 : ℤ))
  | 0, 1, 3, 0 => some (3, -(zeta 5 ^ (-2 : ℤ)))
  | 0, 1, 3, 1 => some (3, -(zeta 5 ^ (-2 : ℤ)))
  -- j = 3 (index 2): vanish (0,0), (0,1), (1,1), (2,1), (3,1), (4,1)
  | 0, 2, 2, 0 => some (0, -zeta 10)
  | 0, 2, 3, 0 => some (0, zeta 10 ^ (-1 : ℤ))
  | 0, 2, 1, 0 => some (1, -(zeta 10 ^ (3 : ℤ)))
  | 0, 2, 4, 0 => some (1, zeta 10 ^ (-3 : ℤ))
  -- j = 4 (index 3): vanish (0,0), (0,1), (1,1), (2,1), (3,1), (4,1)
  | 0, 3, 2, 0 => some (0, -zeta 5)
  | 0, 3, 3, 0 => some (0, zeta 5 ^ (-1 : ℤ))
  | 0, 3, 1, 0 => some (1, -(zeta 5 ^ (-2 : ℤ)))
  | 0, 3, 4, 0 => some (1, zeta 5 ^ (2 : ℤ))
  -- j = 5 (index 4): vanish (0,0), (0,1)
  | 0, 4, 1, 0 => some (4, zeta 20)
  | 0, 4, 1, 1 => some (4, zeta 5 ^ (-1 : ℤ))
  | 0, 4, 4, 0 => some (4, -(zeta 20 ^ (9 : ℤ)))
  | 0, 4, 4, 1 => some (4, -zeta 5)
  | 0, 4, 2, 0 => some (5, zeta 20 ^ (-3 : ℤ))
  | 0, 4, 2, 1 => some (5, zeta 5 ^ (-2 : ℤ))
  | 0, 4, 3, 0 => some (5, -(zeta 20 ^ (-7 : ℤ)))
  | 0, 4, 3, 1 => some (5, -(zeta 5 ^ (2 : ℤ)))
  -- j = 6 (index 5): vanish (0,0), (0,1)
  | 0, 5, 1, 0 => some (4, zeta 20 ^ (-3 : ℤ))
  | 0, 5, 1, 1 => some (4, zeta 5 ^ (-2 : ℤ))
  | 0, 5, 4, 0 => some (4, -(zeta 20 ^ (-7 : ℤ)))
  | 0, 5, 4, 1 => some (4, -(zeta 5 ^ (2 : ℤ)))
  | 0, 5, 2, 0 => some (5, zeta 20 ^ (9 : ℤ))
  | 0, 5, 2, 1 => some (5, zeta 5)
  | 0, 5, 3, 0 => some (5, -zeta 20)
  | 0, 5, 3, 1 => some (5, -(zeta 5 ^ (-1 : ℤ)))
  -- Family A₂ (i = 1): 48 contributing pairs; remaining 42 vanish by rule (V)
  -- j = 1 (index 0): vanish (0,0), (0,1), (0,2), (1,1), (2,1), (3,1), (4,1)
  | 1, 0, 1, 0 => some (2, zeta 30 ^ (-1 : ℤ))
  | 1, 0, 1, 2 => some (2, zeta 5 ^ (-1 : ℤ))
  | 1, 0, 4, 0 => some (2, -zeta 6)
  | 1, 0, 4, 2 => some (2, -1)
  | 1, 0, 2, 0 => some (3, zeta 30 ^ (-7 : ℤ))
  | 1, 0, 2, 2 => some (3, zeta 5 ^ (-2 : ℤ))
  | 1, 0, 3, 0 => some (3, -zeta 6)
  | 1, 0, 3, 2 => some (3, -1)
  -- j = 2 (index 1): vanish (0,0), (0,1), (0,2), (1,1), (2,1), (3,1), (4,1)
  | 1, 1, 1, 0 => some (2, zeta 30 ^ (-7 : ℤ))
  | 1, 1, 1, 2 => some (2, zeta 5 ^ (-2 : ℤ))
  | 1, 1, 4, 0 => some (2, -(zeta 30 ^ (11 : ℤ)))
  | 1, 1, 4, 2 => some (2, -zeta 5)
  | 1, 1, 2, 0 => some (3, zeta 30 ^ (11 : ℤ))
  | 1, 1, 2, 2 => some (3, zeta 5)
  | 1, 1, 3, 0 => some (3, -(zeta 30 ^ (-13 : ℤ)))
  | 1, 1, 3, 2 => some (3, -(zeta 5 ^ (2 : ℤ)))
  -- j = 3 (index 2): vanish (0,1), (1,1), (2,0), (2,1), (2,2), (3,1), (4,1)
  | 1, 2, 0, 0 => some (0, zeta 15)
  | 1, 2, 0, 2 => some (0, zeta 10 ^ (-1 : ℤ))
  | 1, 2, 4, 0 => some (0, -(zeta 15 ^ (4 : ℤ)))
  | 1, 2, 4, 2 => some (0, -zeta 10)
  | 1, 2, 1, 0 => some (1, zeta 15 ^ (-2 : ℤ))
  | 1, 2, 1, 2 => some (1, zeta 10 ^ (-3 : ℤ))
  | 1, 2, 3, 0 => some (1, -(zeta 15 ^ (7 : ℤ)))
  | 1, 2, 3, 2 => some (1, -(zeta 10 ^ (3 : ℤ)))
  -- j = 4 (index 3): vanish (0,1), (1,1), (2,0), (2,1), (2,2), (3,1), (4,1)
  | 1, 3, 0, 0 => some (0, zeta 30 ^ (-1 : ℤ))
  | 1, 3, 0, 2 => some (0, zeta 5 ^ (-1 : ℤ))
  | 1, 3, 4, 0 => some (0, -(zeta 30 ^ (11 : ℤ)))
  | 1, 3, 4, 2 => some (0, -zeta 5)
  | 1, 3, 1, 0 => some (1, zeta 30 ^ (-13 : ℤ))
  | 1, 3, 1, 2 => some (1, zeta 5 ^ (2 : ℤ))
  | 1, 3, 3, 0 => some (1, -(zeta 30 ^ (-7 : ℤ)))
  | 1, 3, 3, 2 => some (1, -(zeta 5 ^ (-2 : ℤ)))
  -- j = 5 (index 4): vanish (0,0), (0,1), (0,2), (1,1), (2,1), (3,1), (4,1)
  | 1, 4, 1, 0 => some (4, zeta 30 ^ (-1 : ℤ))
  | 1, 4, 1, 2 => some (4, zeta 5 ^ (-1 : ℤ))
  | 1, 4, 4, 0 => some (4, -(zeta 30 ^ (11 : ℤ)))
  | 1, 4, 4, 2 => some (4, -zeta 5)
  | 1, 4, 2, 0 => some (5, zeta 30 ^ (-7 : ℤ))
  | 1, 4, 2, 2 => some (5, zeta 5 ^ (-2 : ℤ))
  | 1, 4, 3, 0 => some (5, -(zeta 30 ^ (-13 : ℤ)))
  | 1, 4, 3, 2 => some (5, -(zeta 5 ^ (2 : ℤ)))
  -- j = 6 (index 5): vanish (0,0), (0,1), (0,2), (1,1), (2,1), (3,1), (4,1)
  | 1, 5, 1, 0 => some (4, zeta 30 ^ (-7 : ℤ))
  | 1, 5, 1, 2 => some (4, zeta 5 ^ (-2 : ℤ))
  | 1, 5, 4, 0 => some (4, -(zeta 30 ^ (-13 : ℤ)))
  | 1, 5, 4, 2 => some (4, -(zeta 5 ^ (2 : ℤ)))
  | 1, 5, 2, 0 => some (5, zeta 30 ^ (11 : ℤ))
  | 1, 5, 2, 2 => some (5, zeta 5)
  | 1, 5, 3, 0 => some (5, -(zeta 30 ^ (-1 : ℤ)))
  | 1, 5, 3, 2 => some (5, -(zeta 5 ^ (-1 : ℤ)))
  | _, _, _, _ => none

/-- Explicit Gauss-sum matrix `Γ_{jk}` for family `i : Fin 2` (`0 ↦ A₁`, `1 ↦ A₂`),
obtained by summing the contributing coefficients `SLedgerEntry i j p` over all classes
`p : Fin 5 × Fin (detSecond i)` that reduce to component `k` (`p5:lem:slaw-ledger`). -/
noncomputable def SLedgerGamma (i : Fin 2) (j k : Fin 6) : ℂ :=
  ∑ p : Fin 5 × Fin (detSecond i),
    match SLedgerEntry i j p with
    | some (k', c) => if k' = k then c else 0
    | none => 0

open MockTheta.IndefiniteTheta (IndefForm coneCQ coneCQbar dualLattice IsDualReps admissibleR)

private lemma A5_mulVec (i : Fin 2) (x : Fin 2 → ℝ) :
    (matOf i).map (Int.cast : ℤ → ℝ) *ᵥ x = ![5 * x 0, -(detSecond i : ℝ) * x 1] := by
  ext k; fin_cases i <;> fin_cases k <;>
    simp [matOf, A1, A2, detSecond, mulVec, dotProduct, Fin.sum_univ_two]

private lemma detSecond_pos (i : Fin 2) : 0 < detSecond i := by fin_cases i <;> decide

private lemma discRep_injective (i : Fin 2) : Function.Injective (discRep i) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hd : (0 : ℝ) < detSecond i := by exact_mod_cast detSecond_pos i
  simp only [discRep, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have e0 : (p.1.1 : ℝ) = q.1.1 := by field_simp at h0; linarith
  have e1 : (p.2.1 : ℝ) = q.2.1 := by
    have := h1; field_simp at this; linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast e0)) (Fin.ext (by exact_mod_cast e1))

private lemma discRep_dualReps (i : Fin 2) :
    IsDualReps (matOf i) (Finset.univ.image (discRep i)) := by
  have hdpos : 0 < detSecond i := detSecond_pos i
  have hdR : (0 : ℝ) < detSecond i := by exact_mod_cast hdpos
  have hdne : (detSecond i : ℝ) ≠ 0 := hdR.ne'
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨![q.1.1, -(q.2.1 : ℤ)], ?_⟩
    rw [A5_mulVec]
    ext k; fin_cases k <;> simp [discRep] <;> field_simp
  · rintro μ ⟨m, hm⟩
    rw [A5_mulVec] at hm
    have hm0 := congrFun hm 0
    have hm1 := congrFun hm 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
    -- μ₀ = m₀ / 5, μ₁ = -m₁ / detSecond i
    set r0 : ℤ := m 0 % 5
    set r1 : ℤ := (-m 1) % detSecond i
    have hr0 : 0 ≤ r0 ∧ r0 < 5 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    have hr1 : 0 ≤ r1 ∧ r1 < detSecond i := ⟨Int.emod_nonneg _ (by exact_mod_cast hdpos.ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast hdpos)⟩
    let q : Fin 5 × Fin (detSecond i) := (⟨r0.toNat, by omega⟩, ⟨r1.toNat, by omega⟩)
    have hq0 : ((q.1.1 : ℕ) : ℤ) = r0 := Int.toNat_of_nonneg hr0.1
    have hq1 : ((q.2.1 : ℕ) : ℤ) = r1 := Int.toNat_of_nonneg hr1.1
    have hmem : discRep i q ∈ Finset.univ.image (discRep i) := Finset.mem_image_of_mem _ (by simp)
    have key : ∀ (q' : Fin 5 × Fin (detSecond i)) (n : Fin 2 → ℤ),
        μ = discRep i q' + (fun k ↦ (n k : ℝ)) ↔ (q'.1.1 : ℤ) + 5 * n 0 = m 0 ∧
          (q'.2.1 : ℤ) + detSecond i * n 1 = -m 1 := by
      intro q' n
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [discRep, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        constructor
        · have : ((q'.1.1 : ℤ) : ℝ) + 5 * (n 0 : ℝ) = (m 0 : ℝ) := by
            rw [← hm0, h0]; push_cast; field_simp
          exact_mod_cast this
        · have : ((q'.2.1 : ℤ) : ℝ) + detSecond i * (n 1 : ℝ) = -(m 1 : ℝ) := by
            rw [← hm1, h1]; push_cast; field_simp
          exact_mod_cast this
      · rintro ⟨h0, h1⟩
        have h0' : ((q'.1.1 : ℤ) : ℝ) + 5 * (n 0 : ℝ) = (m 0 : ℝ) := by exact_mod_cast h0
        have h1' : ((q'.2.1 : ℤ) : ℝ) + detSecond i * (n 1 : ℝ) = -(m 1 : ℝ) := by exact_mod_cast h1
        have hμ0 : μ 0 = (q'.1.1 : ℝ) / 5 + (n 0 : ℝ) := by
          push_cast at h0'; field_simp; linarith
        have hμ1 : μ 1 = (q'.2.1 : ℝ) / (detSecond i : ℝ) + (n 1 : ℝ) := by
          push_cast at h1'; field_simp; linarith
        ext k; fin_cases k
        · exact hμ0
        · exact hμ1
    refine ⟨(⟨discRep i q, hmem⟩, ![m 0 / 5, (-m 1) / detSecond i]), ?_, ?_⟩
    · show μ = discRep i q + _
      refine (key q _).2 ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_zero]; rw [hq0]; omega
      · show (q.2.1 : ℤ) + (detSecond i : ℤ) * ((-m 1) / detSecond i) = -m 1
        rw [hq1]
        exact Int.emod_add_mul_ediv (-m 1) (detSecond i : ℤ)
    · rintro ⟨⟨p', hp'⟩, n⟩ h
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨k0, k1⟩ := (key q' n).1 h
      have hq'0 : (q'.1.1 : ℤ) = r0 := by
        have := q'.1.2; omega
      have hq'1 : (q'.2.1 : ℤ) = r1 := by
        have hlt : (q'.2.1 : ℤ) < detSecond i := by exact_mod_cast q'.2.2
        simp only [r1]; rw [← k1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hlt]
      have hqq : q' = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst hqq
      refine Prod.ext rfl ?_
      ext k; fin_cases k
      · show n 0 = m 0 / 5
        omega
      · show n 1 = (-m 1) / detSecond i
        have hd0 : (detSecond i : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
        have e : (detSecond i : ℤ) * n 1 = (detSecond i : ℤ) * ((-m 1) / detSecond i) := by
          have := Int.emod_add_mul_ediv (-m 1) (detSecond i : ℤ)
          simp only [r1] at hq1; rw [hq1] at k1; linarith
        exact mul_left_cancel₀ hd0 e


private lemma Q5_c (i : Fin 2) (x : Fin 2 → ℝ) :
    Q5 i x = (5 * x 0 ^ 2 - (detSecond i : ℝ) * x 1 ^ 2) / 2 := by
  fin_cases i <;>
    simp [Q5, MockTheta.IndefiniteTheta.quadForm, matOf, A1, A2, detSecond, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

private lemma B5_c (i : Fin 2) (x y : Fin 2 → ℝ) :
    B5 i x y = 5 * x 0 * y 0 - (detSecond i : ℝ) * x 1 * y 1 := by
  fin_cases i <;>
    simp [B5, MockTheta.IndefiniteTheta.bilinForm, matOf, A1, A2, detSecond, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- `A_i` as a `IndefiniteTheta.IndefForm` (copy for this file). -/
private noncomputable def A5F (i : Fin 2) : IndefForm 2 where
  A := matOf i
  isSymm := by fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;> rfl)
  det_ne_zero := by fin_cases i <;> decide
  exists_neg := ⟨![0, 1], by
    change Q5 i ![0, 1] < 0
    rw [Q5_c]; fin_cases i <;> simp [detSecond] <;> norm_num⟩
  max_neg_dim := by
    intro V hV
    by_contra hgt
    have hle : Module.finrank ℝ V ≤ Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le V
    have hfin2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    have heq : Module.finrank ℝ V = Module.finrank ℝ (Fin 2 → ℝ) := by omega
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq heq
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ V := by rw [htop]; trivial
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hneg := hV _ hmem hne
    change Q5 i ![1, 0] < 0 at hneg
    rw [Q5_c] at hneg; simp at hneg; linarith

private lemma Q5_cv (i cIdx : Fin 2) : Q5 i (cVec i cIdx) = -15 := by
  rw [Q5_c]; fin_cases i <;> fin_cases cIdx <;>
    simp [cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2, detSecond] <;> norm_num

private lemma cVec_memF (i cIdx : Fin 2) : cVec i cIdx ∈ coneCQbar (A5F i).A (cVec1 i) := by
  refine Or.inl ⟨Q5_cv i cIdx |>.trans_lt (by norm_num), ?_⟩
  change B5 i (cVec i cIdx) (cVec1 i) < 0
  rw [B5_c]; fin_cases i <;> fin_cases cIdx <;>
    simp [cVec, cVec1, cVec2, c1_1, c1_2, c2_1, c2_2, detSecond] <;> norm_num

private lemma admissible_univ (i cIdx : Fin 2) : admissibleR (A5F i).A (cVec i cIdx) = Set.univ := by
  unfold admissibleR
  have : quadForm (A5F i).A (cVec i cIdx) < 0 := by
    change Q5 i (cVec i cIdx) < 0; rw [Q5_cv]; norm_num
  simp [this]

private lemma det_A5 (i : Fin 2) : -(((matOf i).det : ℤ) : ℝ) = ((5 * detSecond i : ℕ) : ℝ) := by
  fin_cases i <;> simp [matOf, A1, A2, detSecond, Matrix.det_fin_two] <;> norm_num

private lemma vth5_S (i : Fin 2) (a b : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i a b (-1 / τ) =
      (I / (Real.sqrt ((5 * detSecond i : ℕ) : ℝ) : ℂ)) * (-I * τ) * cexp (2 * π * I * (B5 i a b : ℂ)) *
        ∑ p : Fin 5 × Fin (detSecond i), vth5 i (b + discRep i p) (-a) τ := by
  have hc₀ : (A5F i).Q (cVec1 i) < 0 := by
    change Q5 i (cVec i 0) < 0; rw [Q5_cv]; norm_num
  have ha : a ∈ admissibleR (A5F i).A (cVec1 i) ∩ admissibleR (A5F i).A (cVec2 i) := by
    rw [show cVec1 i = cVec i 0 from rfl, show cVec2 i = cVec i 1 from rfl, admissible_univ,
      admissible_univ]; trivial
  have hb : b ∈ admissibleR (A5F i).A (cVec1 i) ∩ admissibleR (A5F i).A (cVec2 i) := by
    rw [show cVec1 i = cVec i 0 from rfl, show cVec2 i = cVec i 1 from rfl, admissible_univ,
      admissible_univ]; trivial
  have h := MockTheta.IndefiniteTheta.indefTheta_ab_S (A5F i) hc₀ (cVec_memF i 0) (cVec_memF i 1) ha hb hτ
    (discRep_dualReps i)
  have hdet : -(((A5F i).A.det : ℤ) : ℝ) = ((5 * detSecond i : ℕ) : ℝ) := det_A5 i
  rw [hdet, MockTheta.LerchSums.sqrtBranch_sq, Finset.sum_image (fun p _ q _ h => discRep_injective i h)] at h
  exact h


private lemma CR_mulVec' (x : Fin 2 → ℝ) :
    Cinv.map (Int.cast : ℤ → ℝ) *ᵥ x = ![-x 0, x 1] := by
  ext k; fin_cases k <;> simp [Cinv, mulVec, dotProduct, Fin.sum_univ_two]

private lemma vec2_eta (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by
  ext k; fin_cases k <;> rfl

private lemma R3one (i : Fin 2) (x0 x1 y0 y1 : ℝ) (τ : ℂ) :
    vth5 i ![x0, x1] ![y0, y1] τ = (-1 : ℂ) ^ 0 * vth5 i ![x0, x1] ![y0, y1] τ := by
  rw [pow_zero, one_mul]

private lemma R3C (i : Fin 2) (x0 x1 y0 y1 : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i ![x0, x1] ![y0, y1] τ = (-1 : ℂ) ^ 1 * vth5 i ![-x0, x1] ![-y0, y1] τ := by
  have h := ((C_involution i).2.2.2 ![x0, x1] ![y0, y1] hτ).2
  rw [CR_mulVec', CR_mulVec'] at h
  rw [h]; simp

private lemma vth5_neg (i : Fin 2) (a b : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i (-a) (-b) τ = -vth5 i a b τ := by
  have hc₀ : (A5F i).Q (cVec1 i) < 0 := by
    change Q5 i (cVec i 0) < 0; rw [Q5_cv]; norm_num
  have ha : a ∈ admissibleR (A5F i).A (cVec1 i) ∩ admissibleR (A5F i).A (cVec2 i) := by
    rw [show cVec1 i = cVec i 0 from rfl, show cVec2 i = cVec i 1 from rfl, admissible_univ,
      admissible_univ]; trivial
  exact MockTheta.IndefiniteTheta.indefTheta_ab_neg (A5F i) hc₀ (cVec_memF i 0) (cVec_memF i 1) ha b hτ

private lemma R3neg (i : Fin 2) (x0 x1 y0 y1 : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i ![x0, x1] ![y0, y1] τ = (-1 : ℂ) ^ 1 * vth5 i ![-x0, -x1] ![-y0, -y1] τ := by
  have h := vth5_neg i ![-x0, -x1] ![-y0, -y1] hτ
  have e1 : -(![-x0, -x1] : Fin 2 → ℝ) = ![x0, x1] := by ext k; fin_cases k <;> simp
  have e2 : -(![-y0, -y1] : Fin 2 → ℝ) = ![y0, y1] := by ext k; fin_cases k <;> simp
  rw [e1, e2] at h
  rw [h]; ring

private lemma R3negC (i : Fin 2) (x0 x1 y0 y1 : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i ![x0, x1] ![y0, y1] τ = (-1 : ℂ) ^ 0 * vth5 i ![x0, -x1] ![y0, -y1] τ := by
  rw [R3C i _ _ _ _ hτ, R3neg i _ _ _ _ hτ, neg_neg, neg_neg]; ring

private lemma R1 (i : Fin 2) {α' : Fin 2 → ℝ} (a : Fin 2 → ℝ) (n : Fin 2 → ℤ)
    (h : α' = a + fun l ↦ (n l : ℝ)) (β : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i α' β τ = vth5 i a β τ := by
  have hc₀ : (A5F i).Q (cVec1 i) < 0 := by
    change Q5 i (cVec i 0) < 0; rw [Q5_cv]; norm_num
  have ha : a ∈ admissibleR (A5F i).A (cVec1 i) ∩ admissibleR (A5F i).A (cVec2 i) := by
    rw [show cVec1 i = cVec i 0 from rfl, show cVec2 i = cVec i 1 from rfl, admissible_univ,
      admissible_univ]; trivial
  rw [h]
  exact MockTheta.IndefiniteTheta.indefTheta_ab_add_int (A5F i) hc₀ (cVec_memF i 0) (cVec_memF i 1) ha β n hτ

private lemma R2 (i : Fin 2) (a : Fin 2 → ℝ) {β' : Fin 2 → ℝ} (b μ : Fin 2 → ℝ)
    (h : β' = b + μ) (z : Fin 2 → ℤ) (hz : ![5 * μ 0, -(detSecond i : ℝ) * μ 1] = fun k ↦ (z k : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    vth5 i a β' τ = cexp (2 * π * I * (B5 i a μ : ℂ)) * vth5 i a b τ := by
  rw [h]
  exact (b_shift i ⟨z, by rw [A5_mulVec]; exact hz⟩ a b hτ).1

private lemma cz (n : ℕ) (k : ℤ) :
    zeta n ^ k = (-1 : ℂ) ^ 0 * cexp (2 * π * I * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  rw [pow_zero, one_mul, MockTheta.SeventhOrder.zeta, ← Complex.exp_int_mul]; congr 1; push_cast; ring

private lemma czn (n : ℕ) (k : ℤ) :
    -(zeta n ^ k) = (-1 : ℂ) ^ 1 * cexp (2 * π * I * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  rw [cz]; ring

private lemma cz1 (n : ℕ) :
    zeta n = (-1 : ℂ) ^ 0 * cexp (2 * π * I * (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  rw [pow_zero, one_mul, MockTheta.SeventhOrder.zeta]; congr 1; push_cast; ring

private lemma cz1n (n : ℕ) :
    -zeta n = (-1 : ℂ) ^ 1 * cexp (2 * π * I * (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  rw [cz1]; ring

private lemma cm1 : (-1 : ℂ) = (-1 : ℂ) ^ 1 * cexp (2 * π * I * ((0 : ℝ) : ℂ)) := by
  simp

private lemma coef_eq (r q : ℝ) (s sc : ℕ) (N : ℤ) (h : r + s / 2 = q + sc / 2 + N) :
    (-1 : ℂ) ^ s * cexp (2 * π * I * (r : ℂ)) = (-1 : ℂ) ^ sc * cexp (2 * π * I * (q : ℂ)) := by
  have hr : (r : ℂ) = q + sc / 2 + N - s / 2 := by
    have : r = q + sc / 2 + N - s / 2 := by linarith
    rw [this]; push_cast; ring
  rw [hr]
  have e : 2 * π * I * ((q : ℂ) + sc / 2 + N - s / 2) =
      2 * π * I * q + sc * (π * I) + N * (2 * π * I) - s * (π * I) := by ring
  rw [e, Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hs : ((-1 : ℂ) ^ s) * ((-1 : ℂ) ^ s) = 1 := by rw [← mul_pow]; norm_num
  field_simp


private lemma gamma_sum (i : Fin 2) (j : Fin 6) (v : Fin 6 → ℂ)
    (f : Fin 5 × Fin (detSecond i) → ℂ)
    (hf : ∀ p, match SLedgerEntry i j p with
      | none => f p = 0
      | some (k, c) => f p = c * v k) :
    ∑ p, f p = ∑ k, SLedgerGamma i j k * v k := by
  unfold SLedgerGamma
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := hf p
  rcases he : SLedgerEntry i j p with _ | ⟨k', c⟩
  · rw [he] at h; simp [h]
  · rw [he] at h
    simp only [h]
    rw [Finset.sum_eq_single k']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

/-- `u_N = e^{2πi/N}`. -/
private noncomputable def uN (N : ℕ) : ℂ := cexp (2 * π * I / N)

private lemma u_cexp (N m : ℕ) (x : ℂ) (t : ℤ) (h : x = 2 * π * I * ((m : ℂ) / N) + t * (2 * π * I)) :
    cexp x = uN N ^ m := by
  rw [uN, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  congr 1; ring

private lemma u_zpow (N n m : ℕ) (k : ℤ) (t : ℤ)
    (h : (k : ℂ) * (2 * π * I / n) = 2 * π * I * ((m : ℂ) / N) + t * (2 * π * I)) :
    zeta n ^ k = uN N ^ m := by
  rw [MockTheta.SeventhOrder.zeta, ← Complex.exp_int_mul]; exact u_cexp N m _ t h

private lemma u_zeta (N n m : ℕ) (t : ℤ)
    (h : 2 * π * I / (n : ℂ) = 2 * π * I * ((m : ℂ) / N) + t * (2 * π * I)) :
    zeta n = uN N ^ m := u_cexp N m _ t h

private lemma u_e (N m : ℕ) (r : ℝ) (t : ℤ)
    (h : 2 * π * I * ((r : ℝ) : ℂ) = 2 * π * I * ((m : ℂ) / N) + t * (2 * π * I)) :
    cexp (2 * π * I * ((r : ℝ) : ℂ)) = uN N ^ m := u_cexp N m _ t h

private lemma u_I (N m : ℕ) (h : 2 * π * I * ((m : ℂ) / N) = π / 2 * I) : I = uN N ^ m := by
  rw [← u_cexp N m (π / 2 * I) 0 (by rw [h]; push_cast; ring), Complex.exp_pi_div_two_mul_I]

private lemma u_cos (N a b : ℕ) (x : ℝ) (t1 t2 : ℤ)
    (h1 : (x : ℂ) * I = 2 * π * I * ((a : ℂ) / N) + t1 * (2 * π * I))
    (h2 : -(x : ℂ) * I = 2 * π * I * ((b : ℂ) / N) + t2 * (2 * π * I)) :
    2 * ((Real.cos x : ℝ) : ℂ) = uN N ^ a + uN N ^ b := by
  rw [Complex.ofReal_cos, Complex.two_cos, u_cexp N a _ t1 h1, u_cexp N b _ t2 h2]

private lemma u_sin (N a b : ℕ) (x : ℝ) (t1 t2 : ℤ)
    (h1 : -(x : ℂ) * I = 2 * π * I * ((a : ℂ) / N) + t1 * (2 * π * I))
    (h2 : (x : ℂ) * I = 2 * π * I * ((b : ℂ) / N) + t2 * (2 * π * I)) :
    ((Real.sin x : ℝ) : ℂ) = (uN N ^ a - uN N ^ b) * I / 2 := by
  have := Complex.two_sin (x : ℂ)
  rw [u_cexp N a _ t1 h1, u_cexp N b _ t2 h2] at this
  rw [Complex.ofReal_sin]; linear_combination this / 2

private lemma cexp_ne_neg_one (x : ℝ) (hx : ∀ n : ℤ, x ≠ 1 / 2 + n) : cexp (2 * π * I * x) ≠ -1 := by
  intro h
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (x : ℂ) = 1 / 2 + n := by
    have h2 : (π : ℂ) * I * (2 * x - 1 - 2 * n) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hπ
    · linear_combination h3 / 2
  have hre := congrArg Complex.re this
  simp at hre
  exact hx n (by linarith)

/-- `Φ₄₀(u₄₀) = 0`. -/
private lemma phi40 : uN 40 ^ 16 - uN 40 ^ 12 + uN 40 ^ 8 - uN 40 ^ 4 + 1 = 0 := by
  set y := uN 40 ^ 4 with hy
  have hy5 : y ^ 5 = -1 := by
    rw [hy, ← pow_mul, u_cexp 40 20 (π * I) 0 (by push_cast; ring) |>.symm, Complex.exp_pi_mul_I]
  have hy1 : y + 1 ≠ 0 := by
    intro h
    have : y = cexp (2 * π * I * ((1 / 10 : ℝ) : ℂ)) := by
      rw [hy, ← u_cexp 40 4 (2 * π * I * ((1 / 10 : ℝ) : ℂ)) 0 (by push_cast; ring)]
    exact cexp_ne_neg_one (1 / 10) (fun n hn => by
      have : (n : ℝ) * 5 = -2 := by linarith
      have : (n : ℤ) * 5 = -2 := by exact_mod_cast this
      omega) (this ▸ (by linear_combination h))
  have hprod : (y + 1) * (y ^ 4 - y ^ 3 + y ^ 2 - y + 1) = 0 := by linear_combination hy5
  have := (mul_eq_zero.1 hprod).resolve_left hy1
  rw [hy] at this; linear_combination this


private lemma e_ne (q : ℚ) (hq : ∀ n : ℤ, (q : ℝ) ≠ 1 / 2 + n) :
    cexp (2 * π * I * (((q : ℝ)) : ℂ)) + 1 ≠ 0 := by
  intro h
  exact cexp_ne_neg_one q hq (by linear_combination h)

/-- `Φ₁₂₀(u₁₂₀) = Φ₃₀(u₁₂₀⁴) = 0`. -/
private lemma phi120 :
    uN 120 ^ 32 + uN 120 ^ 28 - uN 120 ^ 20 - uN 120 ^ 16 - uN 120 ^ 12 + uN 120 ^ 4 + 1 = 0 := by
  set y := uN 120 ^ 4 with hy
  have hyk : ∀ k : ℕ, y ^ k = cexp (2 * π * I * (((k / 30 : ℚ) : ℝ) : ℂ)) := by
    intro k
    rw [hy, ← pow_mul, ← u_cexp 120 (4 * k) (2 * π * I * (((k / 30 : ℚ) : ℝ) : ℂ)) 0
      (by push_cast; ring)]
  have hy15 : y ^ 15 = -1 := by
    rw [hyk 15]
    push_cast
    rw [show 2 * (π : ℂ) * I * (15 / 30) = π * I by ring, Complex.exp_pi_mul_I]
  have ne : ∀ k : ℕ, (∀ n : ℤ, (k : ℤ) ≠ 15 + 30 * n) → y ^ k + 1 ≠ 0 := by
    intro k hk
    rw [hyk k]
    refine e_ne _ fun n hn => hk n ?_
    have : ((k : ℝ) / 30) = 1 / 2 + n := by push_cast at hn; linarith
    have : (k : ℝ) = 15 + 30 * n := by field_simp at this; linarith
    exact_mod_cast this
  have h1 : y + 1 ≠ 0 := by simpa using ne 1 (fun n => by omega)
  have h3 : y ^ 3 + 1 ≠ 0 := ne 3 (fun n => by omega)
  have h5 : y ^ 5 + 1 ≠ 0 := ne 5 (fun n => by omega)
  have hB : y ^ 2 - y + 1 ≠ 0 := fun h => h3 (by linear_combination (y + 1) * h)
  have hC : y ^ 4 - y ^ 3 + y ^ 2 - y + 1 ≠ 0 := fun h => h5 (by linear_combination (y + 1) * h)
  have hprod : (y + 1) * (y ^ 2 - y + 1) * (y ^ 4 - y ^ 3 + y ^ 2 - y + 1) *
      (y ^ 8 + y ^ 7 - y ^ 5 - y ^ 4 - y ^ 3 + y + 1) = 0 := by linear_combination hy15
  have := (mul_eq_zero.1 hprod).resolve_left (mul_ne_zero (mul_ne_zero h1 hB) hC)
  rw [hy] at this; linear_combination this


private lemma sq2_u (N a b : ℕ) (t1 t2 : ℤ)
    (h1 : ((π / 4 : ℝ) : ℂ) * I = 2 * π * I * ((a : ℂ) / N) + t1 * (2 * π * I))
    (h2 : -((π / 4 : ℝ) : ℂ) * I = 2 * π * I * ((b : ℂ) / N) + t2 * (2 * π * I)) :
    ((Real.sqrt 2 : ℝ) : ℂ) = uN N ^ a + uN N ^ b := by
  rw [← u_cos N a b (π / 4) t1 t2 h1 h2, Real.cos_pi_div_four]; push_cast; ring

private lemma sq3_u (N a b : ℕ) (t1 t2 : ℤ)
    (h1 : ((π / 6 : ℝ) : ℂ) * I = 2 * π * I * ((a : ℂ) / N) + t1 * (2 * π * I))
    (h2 : -((π / 6 : ℝ) : ℂ) * I = 2 * π * I * ((b : ℂ) / N) + t2 * (2 * π * I)) :
    ((Real.sqrt 3 : ℝ) : ℂ) = uN N ^ a + uN N ^ b := by
  rw [← u_cos N a b (π / 6) t1 t2 h1 h2, Real.cos_pi_div_six]; push_cast; ring

private lemma sq5_u (N a b : ℕ) (t1 t2 : ℤ)
    (h1 : ((π / 5 : ℝ) : ℂ) * I = 2 * π * I * ((a : ℂ) / N) + t1 * (2 * π * I))
    (h2 : -((π / 5 : ℝ) : ℂ) * I = 2 * π * I * ((b : ℂ) / N) + t2 * (2 * π * I)) :
    ((Real.sqrt 5 : ℝ) : ℂ) = 2 * (uN N ^ a + uN N ^ b) - 1 := by
  rw [← u_cos N a b (π / 5) t1 t2 h1 h2, Real.cos_pi_div_five]; push_cast; ring

private lemma sq2_40 : ((Real.sqrt 2 : ℝ) : ℂ) = uN 40 ^ 5 + uN 40 ^ 35 :=
  sq2_u 40 5 35 0 (-1) (by push_cast; ring) (by push_cast; ring)
private lemma sq5_40 : ((Real.sqrt 5 : ℝ) : ℂ) = 2 * (uN 40 ^ 4 + uN 40 ^ 36) - 1 :=
  sq5_u 40 4 36 0 (-1) (by push_cast; ring) (by push_cast; ring)
private lemma sin1_40 : ((Real.sin (π / 5) : ℝ) : ℂ) = (uN 40 ^ 36 - uN 40 ^ 4) * I / 2 :=
  u_sin 40 36 4 (π / 5) (-1) 0 (by push_cast; ring) (by push_cast; ring)
private lemma sin2_40 : ((Real.sin (2 * π / 5) : ℝ) : ℂ) = (uN 40 ^ 32 - uN 40 ^ 8) * I / 2 :=
  u_sin 40 32 8 (2 * π / 5) (-1) 0 (by push_cast; ring) (by push_cast; ring)
private lemma I_40 : I = uN 40 ^ 10 := u_I 40 10 (by push_cast; ring)

private lemma sq2_120 : ((Real.sqrt 2 : ℝ) : ℂ) = uN 120 ^ 15 + uN 120 ^ 105 :=
  sq2_u 120 15 105 0 (-1) (by push_cast; ring) (by push_cast; ring)
private lemma sq3_120 : ((Real.sqrt 3 : ℝ) : ℂ) = uN 120 ^ 10 + uN 120 ^ 110 :=
  sq3_u 120 10 110 0 (-1) (by push_cast; ring) (by push_cast; ring)
private lemma sq5_120 : ((Real.sqrt 5 : ℝ) : ℂ) = 2 * (uN 120 ^ 12 + uN 120 ^ 108) - 1 :=
  sq5_u 120 12 108 0 (-1) (by push_cast; ring) (by push_cast; ring)
private lemma sin1_120 : ((Real.sin (π / 5) : ℝ) : ℂ) = (uN 120 ^ 108 - uN 120 ^ 12) * I / 2 :=
  u_sin 120 108 12 (π / 5) (-1) 0 (by push_cast; ring) (by push_cast; ring)
private lemma sin2_120 : ((Real.sin (2 * π / 5) : ℝ) : ℂ) = (uN 120 ^ 96 - uN 120 ^ 24) * I / 2 :=
  u_sin 120 96 24 (2 * π / 5) (-1) 0 (by push_cast; ring) (by push_cast; ring)
private lemma I_120 : I = uN 120 ^ 30 := u_I 120 30 (by push_cast; ring)

private lemma sqrt10_c : ((Real.sqrt 10 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt15_c : ((Real.sqrt 15 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num

private lemma div_sqrt2_c (x : ℝ) : ((x / Real.sqrt 2 : ℝ) : ℂ) = (x : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  push_cast
  field_simp
  linear_combination (-(x : ℂ)) * h2
private lemma sum_ds0 (g : Fin (detSecond 0) → ℂ) :
    ∑ b, g b = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := Fin.sum_univ_two g

private lemma sum_ds1 (g : Fin (detSecond 1) → ℂ) :
    ∑ b, g b = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ := Fin.sum_univ_three g

private lemma inv_sqrt2_c : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  field_simp
  linear_combination -h2
private lemma M5C_0_0 : M5C 0 0 = 0 := by simp [M5C, M5]
private lemma M5C_0_1 : M5C 0 1 = 0 := by simp [M5C, M5]
private lemma M5C_0_2 : M5C 0 2 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) := by simp [M5C, M5]
private lemma M5C_0_3 : M5C 0 3 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) := by simp [M5C, M5]
private lemma M5C_0_4 : M5C 0 4 = 0 := by simp [M5C, M5]
private lemma M5C_0_5 : M5C 0 5 = 0 := by simp [M5C, M5]
private lemma M5C_1_0 : M5C 1 0 = 0 := by simp [M5C, M5]
private lemma M5C_1_1 : M5C 1 1 = 0 := by simp [M5C, M5]
private lemma M5C_1_2 : M5C 1 2 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) := by simp [M5C, M5]
private lemma M5C_1_3 : M5C 1 3 = -(((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ)) := by simp [M5C, M5]
private lemma M5C_1_4 : M5C 1 4 = 0 := by simp [M5C, M5]
private lemma M5C_1_5 : M5C 1 5 = 0 := by simp [M5C, M5]
private lemma M5C_2_0 : M5C 2 0 = ((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by rw [← div_sqrt2_c]; simp [M5C, M5]; try ring
private lemma M5C_2_1 : M5C 2 1 = ((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by rw [← div_sqrt2_c]; simp [M5C, M5]; try ring
private lemma M5C_2_2 : M5C 2 2 = 0 := by simp [M5C, M5]
private lemma M5C_2_3 : M5C 2 3 = 0 := by simp [M5C, M5]
private lemma M5C_2_4 : M5C 2 4 = 0 := by simp [M5C, M5]
private lemma M5C_2_5 : M5C 2 5 = 0 := by simp [M5C, M5]
private lemma M5C_3_0 : M5C 3 0 = ((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by rw [← div_sqrt2_c]; simp [M5C, M5]; try ring
private lemma M5C_3_1 : M5C 3 1 = -(((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by rw [← div_sqrt2_c]; simp [M5C, M5]; try ring
private lemma M5C_3_2 : M5C 3 2 = 0 := by simp [M5C, M5]
private lemma M5C_3_3 : M5C 3 3 = 0 := by simp [M5C, M5]
private lemma M5C_3_4 : M5C 3 4 = 0 := by simp [M5C, M5]
private lemma M5C_3_5 : M5C 3 5 = 0 := by simp [M5C, M5]
private lemma M5C_4_0 : M5C 4 0 = 0 := by simp [M5C, M5]
private lemma M5C_4_1 : M5C 4 1 = 0 := by simp [M5C, M5]
private lemma M5C_4_2 : M5C 4 2 = 0 := by simp [M5C, M5]
private lemma M5C_4_3 : M5C 4 3 = 0 := by simp [M5C, M5]
private lemma M5C_4_4 : M5C 4 4 = ((Real.sin (2 * π / 5) : ℝ) : ℂ) := by simp [M5C, M5]
private lemma M5C_4_5 : M5C 4 5 = ((Real.sin (π / 5) : ℝ) : ℂ) := by simp [M5C, M5]
private lemma M5C_5_0 : M5C 5 0 = 0 := by simp [M5C, M5]
private lemma M5C_5_1 : M5C 5 1 = 0 := by simp [M5C, M5]
private lemma M5C_5_2 : M5C 5 2 = 0 := by simp [M5C, M5]
private lemma M5C_5_3 : M5C 5 3 = 0 := by simp [M5C, M5]
private lemma M5C_5_4 : M5C 5 4 = ((Real.sin (π / 5) : ℝ) : ℂ) := by simp [M5C, M5]
private lemma M5C_5_5 : M5C 5 5 = -((Real.sin (2 * π / 5) : ℝ) : ℂ) := by simp [M5C, M5]
set_option linter.style.longLine false in
private lemma slrow_0_0 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 0)) :
    match SLedgerEntry 0 0 p with
    | none => vth5 0 (dataB 0 0 + discRep 0 p) (-dataA 0 0) τ = 0
    | some (k, c) =>
      vth5 0 (dataB 0 0 + discRep 0 p) (-dataA 0 0) τ =
        c * vth5 0 (dataA 0 k) (dataB 0 k) τ := by
  fin_cases p
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 0 + discRep 0 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (1 / 4) (-1 / 10) 0 hτ
    rw [R1 0 (α' := ![-0, (1 / 4)]) ![0, (1 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (1 / 4)] (β' := ![-(-1 / 10), 0]) ![(-1 / 10), 0] ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (1 / 4)] ![(1 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 0 + discRep 0 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (3 / 4) (-1 / 10) 0 hτ
    rw [R1 0 (α' := ![-0, (3 / 4)]) ![0, (3 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (3 / 4)] (β' := ![-(-1 / 10), 0]) ![(-1 / 10), 0] ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (3 / 4)] ![(1 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [cz 10 (-1)]
    rw [show dataB 0 0 + discRep 0 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (1 / 5) (1 / 4) (-1 / 10) 0 τ]
    rw [R1 0 (α' := ![(1 / 5), (1 / 4)]) (dataA 0 2) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![(-1 / 10), 0]) (dataB 0 2) ![(-3 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-3), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-3 / 5), (-1)] = (-1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 10) ((((-1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [cz 10 (-1)]
    rw [show dataB 0 0 + discRep 0 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (1 / 5) (3 / 4) (-1 / 10) 0 hτ]
    rw [R1 0 (α' := ![(1 / 5), -(3 / 4)]) (dataA 0 2) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![(-1 / 10), -0]) (dataB 0 2) ![(-3 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-3), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-3 / 5), (-1)] = (-1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 10) ((((-1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [cz 5 (-1)]
    rw [show dataB 0 0 + discRep 0 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (2 / 5) (1 / 4) (-1 / 10) 0 τ]
    rw [R1 0 (α' := ![(2 / 5), (1 / 4)]) (dataA 0 3) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![(-1 / 10), 0]) (dataB 0 3) ![(-3 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-3), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-3 / 5), (-2)] = (-1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [cz 5 (-1)]
    rw [show dataB 0 0 + discRep 0 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (2 / 5) (3 / 4) (-1 / 10) 0 hτ]
    rw [R1 0 (α' := ![(2 / 5), -(3 / 4)]) (dataA 0 3) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![(-1 / 10), -0]) (dataB 0 3) ![(-3 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-3), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-3 / 5), (-2)] = (-1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [cz1n 5]
    rw [show dataB 0 0 + discRep 0 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (3 / 5) (1 / 4) (-1 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(3 / 5), (1 / 4)]) (dataA 0 3) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![-(-1 / 10), 0]) (dataB 0 3) ![(-2 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-2 / 5), (-2)] = (1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [cz1n 5]
    rw [show dataB 0 0 + discRep 0 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (3 / 5) (3 / 4) (-1 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(3 / 5), -(3 / 4)]) (dataA 0 3) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![-(-1 / 10), -0]) (dataB 0 3) ![(-2 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-2 / 5), (-2)] = (1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [cz1n 10]
    rw [show dataB 0 0 + discRep 0 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (4 / 5) (1 / 4) (-1 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(4 / 5), (1 / 4)]) (dataA 0 2) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![-(-1 / 10), 0]) (dataB 0 2) ![(-2 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-2 / 5), (-1)] = (1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 10) (((1 : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [cz1n 10]
    rw [show dataB 0 0 + discRep 0 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 0 = ![(-1 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (4 / 5) (3 / 4) (-1 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(4 / 5), -(3 / 4)]) (dataA 0 2) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![-(-1 / 10), -0]) (dataB 0 2) ![(-2 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-2 / 5), (-1)] = (1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 10) (((1 : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_0_1 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 0)) :
    match SLedgerEntry 0 1 p with
    | none => vth5 0 (dataB 0 1 + discRep 0 p) (-dataA 0 1) τ = 0
    | some (k, c) =>
      vth5 0 (dataB 0 1 + discRep 0 p) (-dataA 0 1) τ =
        c * vth5 0 (dataA 0 k) (dataB 0 k) τ := by
  fin_cases p
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 1 + discRep 0 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (1 / 4) (-3 / 10) 0 hτ
    rw [R1 0 (α' := ![-0, (1 / 4)]) ![0, (1 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (1 / 4)] (β' := ![-(-3 / 10), 0]) ![(-3 / 10), 0] ![(3 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![3, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (1 / 4)] ![(3 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 1 + discRep 0 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (3 / 4) (-3 / 10) 0 hτ
    rw [R1 0 (α' := ![-0, (3 / 4)]) ![0, (3 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (3 / 4)] (β' := ![-(-3 / 10), 0]) ![(-3 / 10), 0] ![(3 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![3, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (3 / 4)] ![(3 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [cz 10 (-3)]
    rw [show dataB 0 1 + discRep 0 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (1 / 5) (1 / 4) (-3 / 10) 0 τ]
    rw [R1 0 (α' := ![(1 / 5), (1 / 4)]) (dataA 0 2) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![(-3 / 10), 0]) (dataB 0 2) ![(-4 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-4), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-4 / 5), (-1)] = (-3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 10) ((((-3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [cz 10 (-3)]
    rw [show dataB 0 1 + discRep 0 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (1 / 5) (3 / 4) (-3 / 10) 0 hτ]
    rw [R1 0 (α' := ![(1 / 5), -(3 / 4)]) (dataA 0 2) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![(-3 / 10), -0]) (dataB 0 2) ![(-4 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-4), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-4 / 5), (-1)] = (-3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 10) ((((-3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [cz 5 (2)]
    rw [show dataB 0 1 + discRep 0 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (2 / 5) (1 / 4) (-3 / 10) 0 τ]
    rw [R1 0 (α' := ![(2 / 5), (1 / 4)]) (dataA 0 3) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![(-3 / 10), 0]) (dataB 0 3) ![(-4 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-4), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-4 / 5), (-2)] = (-3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [cz 5 (2)]
    rw [show dataB 0 1 + discRep 0 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (2 / 5) (3 / 4) (-3 / 10) 0 hτ]
    rw [R1 0 (α' := ![(2 / 5), -(3 / 4)]) (dataA 0 3) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![(-3 / 10), -0]) (dataB 0 3) ![(-4 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-4), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-4 / 5), (-2)] = (-3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [czn 5 (-2)]
    rw [show dataB 0 1 + discRep 0 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (3 / 5) (1 / 4) (-3 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(3 / 5), (1 / 4)]) (dataA 0 3) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![-(-3 / 10), 0]) (dataB 0 3) ![(-1 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-1 / 5), (-2)] = (3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ
    rw [czn 5 (-2)]
    rw [show dataB 0 1 + discRep 0 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (3 / 5) (3 / 4) (-3 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(3 / 5), -(3 / 4)]) (dataA 0 3) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 3) (β' := ![-(-3 / 10), -0]) (dataB 0 3) ![(-1 / 5), (-2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 4] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 3) ![(-1 / 5), (-2)] = (3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [czn 10 (3)]
    rw [show dataB 0 1 + discRep 0 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (4 / 5) (1 / 4) (-3 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(4 / 5), (1 / 4)]) (dataA 0 2) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![-(-3 / 10), 0]) (dataB 0 2) ![(-1 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-1 / 5), (-1)] = (3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 10) ((((3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ
    rw [czn 10 (3)]
    rw [show dataB 0 1 + discRep 0 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 1 = ![(-3 / 10), 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (4 / 5) (3 / 4) (-3 / 10) 0 hτ]
    rw [R1 0 (α' := ![-(4 / 5), -(3 / 4)]) (dataA 0 2) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 2) (β' := ![-(-3 / 10), -0]) (dataB 0 2) ![(-1 / 5), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 2) ![(-1 / 5), (-1)] = (3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 10) ((((3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_0_2 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 0)) :
    match SLedgerEntry 0 2 p with
    | none => vth5 0 (dataB 0 2 + discRep 0 p) (-dataA 0 2) τ = 0
    | some (k, c) =>
      vth5 0 (dataB 0 2 + discRep 0 p) (-dataA 0 2) τ =
        c * vth5 0 (dataA 0 k) (dataB 0 k) τ := by
  fin_cases p
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 2 + discRep 0 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![(1 / 2), 1] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 (1 / 2) 1 (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-(1 / 2), 1]) ![(1 / 2), 1] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(1 / 2), 1] (β' := ![-(-1 / 5), (-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(1 / 2), 1] ![(2 / 5), 0] = 1 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 1 (0 : ℝ) 1 1 (1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 2 + discRep 0 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![(1 / 2), (3 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 (1 / 2) (3 / 2) (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-(1 / 2), (3 / 2)]) ![(1 / 2), (3 / 2)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(1 / 2), (3 / 2)] (β' := ![-(-1 / 5), (-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(1 / 2), (3 / 2)] ![(2 / 5), 0] = 1 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 1 (0 : ℝ) 1 1 (1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ
    rw [czn 10 (3)]
    rw [show dataB 0 2 + discRep 0 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(7 / 10), 1] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (7 / 10) 1 (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(7 / 10), 1]) (dataA 0 1) ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 1) (β' := ![-(-1 / 5), (-1 / 4)]) (dataB 0 1) ![(1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 1) ![(1 / 5), (-1 / 2)] = (3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 10) ((((3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 2 + discRep 0 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(7 / 10), (3 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (7 / 10) (3 / 2) (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(7 / 10), -(3 / 2)]) ![(7 / 10), (3 / 2)] ![0, (-3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(7 / 10), (3 / 2)] (β' := ![(-1 / 5), -(-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(7 / 10), (3 / 2)] ![0, (1 / 2)] = (-3 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-3 / 2) (0 : ℝ) 0 1 (-2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = -zeta 10 * vth5 0 (dataA 0 0) (dataB 0 0) τ
    rw [cz1n 10]
    rw [show dataB 0 2 + discRep 0 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(9 / 10), 1] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (9 / 10) 1 (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(9 / 10), 1]) (dataA 0 0) ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 0) (β' := ![-(-1 / 5), (-1 / 4)]) (dataB 0 0) ![(1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 0) ![(1 / 5), (-1 / 2)] = (1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 10) (((1 : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 2 + discRep 0 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(9 / 10), (3 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (9 / 10) (3 / 2) (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(9 / 10), -(3 / 2)]) ![(9 / 10), (3 / 2)] ![0, (-3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(9 / 10), (3 / 2)] (β' := ![(-1 / 5), -(-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(9 / 10), (3 / 2)] ![0, (1 / 2)] = (-3 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-3 / 2) (0 : ℝ) 0 1 (-2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ
    rw [cz 10 (-1)]
    rw [show dataB 0 2 + discRep 0 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(11 / 10), 1] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (11 / 10) 1 (-1 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(11 / 10), 1]) (dataA 0 0) ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 0) (β' := ![(-1 / 5), (-1 / 4)]) (dataB 0 0) ![(-1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 0) ![(-1 / 5), (-1 / 2)] = (-1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 10) ((((-1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 2 + discRep 0 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(11 / 10), (3 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (11 / 10) (3 / 2) (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(11 / 10), -(3 / 2)]) ![(11 / 10), (3 / 2)] ![0, (-3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(11 / 10), (3 / 2)] (β' := ![(-1 / 5), -(-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(11 / 10), (3 / 2)] ![0, (1 / 2)] = (-3 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-3 / 2) (0 : ℝ) 0 1 (-2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ
    rw [cz 10 (-3)]
    rw [show dataB 0 2 + discRep 0 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(13 / 10), 1] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (13 / 10) 1 (-1 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(13 / 10), 1]) (dataA 0 1) ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 1) (β' := ![(-1 / 5), (-1 / 4)]) (dataB 0 1) ![(-1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 1) ![(-1 / 5), (-1 / 2)] = (-3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 10) ((((-3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 2 + discRep 0 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(13 / 10), (3 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 2 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (13 / 10) (3 / 2) (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(13 / 10), -(3 / 2)]) ![(13 / 10), (3 / 2)] ![0, (-3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(13 / 10), (3 / 2)] (β' := ![(-1 / 5), -(-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(13 / 10), (3 / 2)] ![0, (1 / 2)] = (-3 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-3 / 2) (0 : ℝ) 0 1 (-2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2

set_option linter.style.longLine false in
private lemma slrow_0_3 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 0)) :
    match SLedgerEntry 0 3 p with
    | none => vth5 0 (dataB 0 3 + discRep 0 p) (-dataA 0 3) τ = 0
    | some (k, c) =>
      vth5 0 (dataB 0 3 + discRep 0 p) (-dataA 0 3) τ =
        c * vth5 0 (dataA 0 k) (dataB 0 k) τ := by
  fin_cases p
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 3 + discRep 0 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![(1 / 2), 2] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 (1 / 2) 2 (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-(1 / 2), 2]) ![(1 / 2), 2] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(1 / 2), 2] (β' := ![-(-2 / 5), (-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(1 / 2), 2] ![(4 / 5), 0] = 2 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 2 (0 : ℝ) 1 1 (2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 3 + discRep 0 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![(1 / 2), (5 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 (1 / 2) (5 / 2) (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-(1 / 2), (5 / 2)]) ![(1 / 2), (5 / 2)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(1 / 2), (5 / 2)] (β' := ![-(-2 / 5), (-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(1 / 2), (5 / 2)] ![(4 / 5), 0] = 2 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 2 (0 : ℝ) 1 1 (2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ
    rw [czn 5 (-2)]
    rw [show dataB 0 3 + discRep 0 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(7 / 10), 2] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (7 / 10) 2 (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(7 / 10), 2]) (dataA 0 1) ![(-1), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 1) (β' := ![-(-2 / 5), (-1 / 4)]) (dataB 0 1) ![(2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 1) ![(2 / 5), (-1 / 2)] = (3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 3 + discRep 0 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(7 / 10), (5 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (7 / 10) (5 / 2) (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(7 / 10), -(5 / 2)]) ![(7 / 10), (5 / 2)] ![0, (-5)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(7 / 10), (5 / 2)] (β' := ![(-2 / 5), -(-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(7 / 10), (5 / 2)] ![0, (1 / 2)] = (-5 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-5 / 2) (0 : ℝ) 0 1 (-3) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = -zeta 5 * vth5 0 (dataA 0 0) (dataB 0 0) τ
    rw [cz1n 5]
    rw [show dataB 0 3 + discRep 0 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(9 / 10), 2] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (9 / 10) 2 (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(9 / 10), 2]) (dataA 0 0) ![(-1), 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 0) (β' := ![-(-2 / 5), (-1 / 4)]) (dataB 0 0) ![(2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 0) ![(2 / 5), (-1 / 2)] = (1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 3 + discRep 0 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(9 / 10), (5 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (9 / 10) (5 / 2) (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(9 / 10), -(5 / 2)]) ![(9 / 10), (5 / 2)] ![0, (-5)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(9 / 10), (5 / 2)] (β' := ![(-2 / 5), -(-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(9 / 10), (5 / 2)] ![0, (1 / 2)] = (-5 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-5 / 2) (0 : ℝ) 0 1 (-3) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ
    rw [cz 5 (-1)]
    rw [show dataB 0 3 + discRep 0 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(11 / 10), 2] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (11 / 10) 2 (-2 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(11 / 10), 2]) (dataA 0 0) ![1, 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 0) (β' := ![(-2 / 5), (-1 / 4)]) (dataB 0 0) ![(-2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 0) ![(-2 / 5), (-1 / 2)] = (-1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 3 + discRep 0 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(11 / 10), (5 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (11 / 10) (5 / 2) (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(11 / 10), -(5 / 2)]) ![(11 / 10), (5 / 2)] ![0, (-5)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(11 / 10), (5 / 2)] (β' := ![(-2 / 5), -(-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(11 / 10), (5 / 2)] ![0, (1 / 2)] = (-5 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-5 / 2) (0 : ℝ) 0 1 (-3) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ
    rw [cz 5 (2)]
    rw [show dataB 0 3 + discRep 0 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(13 / 10), 2] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (13 / 10) 2 (-2 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(13 / 10), 2]) (dataA 0 1) ![1, 2] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 1) (β' := ![(-2 / 5), (-1 / 4)]) (dataB 0 1) ![(-2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 1) ![(-2 / 5), (-1 / 2)] = (-3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 3 + discRep 0 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(13 / 10), (5 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 3 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 0 (13 / 10) (5 / 2) (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![(13 / 10), -(5 / 2)]) ![(13 / 10), (5 / 2)] ![0, (-5)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![(13 / 10), (5 / 2)] (β' := ![(-2 / 5), -(-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![0, (1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![(13 / 10), (5 / 2)] ![0, (1 / 2)] = (-5 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-5 / 2) (0 : ℝ) 0 1 (-3) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2

set_option linter.style.longLine false in
private lemma slrow_0_4 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 0)) :
    match SLedgerEntry 0 4 p with
    | none => vth5 0 (dataB 0 4 + discRep 0 p) (-dataA 0 4) τ = 0
    | some (k, c) =>
      vth5 0 (dataB 0 4 + discRep 0 p) (-dataA 0 4) τ =
        c * vth5 0 (dataA 0 k) (dataB 0 k) τ := by
  fin_cases p
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 4 + discRep 0 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (1 / 4) (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-0, (1 / 4)]) ![0, (1 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (1 / 4)] (β' := ![-(-1 / 5), (-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (1 / 4)] ![(2 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 4 + discRep 0 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (3 / 4) (-1 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-0, (3 / 4)]) ![0, (3 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (3 / 4)] (β' := ![-(-1 / 5), (-1 / 4)]) ![(-1 / 5), (-1 / 4)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (3 / 4)] ![(2 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 20 * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [cz1 20]
    rw [show dataB 0 4 + discRep 0 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (1 / 5) (1 / 4) (-1 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(1 / 5), (1 / 4)]) (dataA 0 4) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![(-1 / 5), (-1 / 4)]) (dataB 0 4) ![(-1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(-1 / 5), (-1 / 2)] = (1 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 20) (((1 : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [cz 5 (-1)]
    rw [show dataB 0 4 + discRep 0 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (1 / 5) (3 / 4) (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![(1 / 5), -(3 / 4)]) (dataA 0 4) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![(-1 / 5), -(-1 / 4)]) (dataB 0 4) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(-1 / 5), 0] = (-1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [cz 20 (-3)]
    rw [show dataB 0 4 + discRep 0 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (2 / 5) (1 / 4) (-1 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(2 / 5), (1 / 4)]) (dataA 0 5) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![(-1 / 5), (-1 / 4)]) (dataB 0 5) ![(-1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(-1 / 5), (-1 / 2)] = (-3 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 20) ((((-3 : ℤ) : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [cz 5 (-2)]
    rw [show dataB 0 4 + discRep 0 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (2 / 5) (3 / 4) (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![(2 / 5), -(3 / 4)]) (dataA 0 5) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![(-1 / 5), -(-1 / 4)]) (dataB 0 5) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(-1 / 5), 0] = (-2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-2 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [czn 20 (-7)]
    rw [show dataB 0 4 + discRep 0 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (3 / 5) (1 / 4) (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(3 / 5), (1 / 4)]) (dataA 0 5) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![-(-1 / 5), (-1 / 4)]) (dataB 0 5) ![(1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(1 / 5), (-1 / 2)] = (13 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (13 / 20) ((((-7 : ℤ) : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [czn 5 (2)]
    rw [show dataB 0 4 + discRep 0 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (3 / 5) (3 / 4) (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(3 / 5), -(3 / 4)]) (dataA 0 5) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![-(-1 / 5), -(-1 / 4)]) (dataB 0 5) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(1 / 5), 0] = (2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (2 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 20 ^ (9 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [czn 20 (9)]
    rw [show dataB 0 4 + discRep 0 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (4 / 5) (1 / 4) (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(4 / 5), (1 / 4)]) (dataA 0 4) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![-(-1 / 5), (-1 / 4)]) (dataB 0 4) ![(1 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(1 / 5), (-1 / 2)] = (9 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (9 / 20) ((((9 : ℤ) : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 0 _ _ τ = -zeta 5 * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [cz1n 5]
    rw [show dataB 0 4 + discRep 0 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 4 = ![(-1 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (4 / 5) (3 / 4) (-1 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(4 / 5), -(3 / 4)]) (dataA 0 4) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![-(-1 / 5), -(-1 / 4)]) (dataB 0 4) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(1 / 5), 0] = (1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_0_5 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 0)) :
    match SLedgerEntry 0 5 p with
    | none => vth5 0 (dataB 0 5 + discRep 0 p) (-dataA 0 5) τ = 0
    | some (k, c) =>
      vth5 0 (dataB 0 5 + discRep 0 p) (-dataA 0 5) τ =
        c * vth5 0 (dataA 0 k) (dataB 0 k) τ := by
  fin_cases p
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 5 + discRep 0 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (1 / 4) (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-0, (1 / 4)]) ![0, (1 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (1 / 4)] (β' := ![-(-2 / 5), (-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (1 / 4)] ![(4 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = 0
    rw [show dataB 0 5 + discRep 0 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 0 0 (3 / 4) (-2 / 5) (-1 / 4) hτ
    rw [R1 0 (α' := ![-0, (3 / 4)]) ![0, (3 / 4)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 0 ![0, (3 / 4)] (β' := ![-(-2 / 5), (-1 / 4)]) ![(-2 / 5), (-1 / 4)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 0 ![0, (3 / 4)] ![(4 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 0 _ _ τ = zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [cz 20 (-3)]
    rw [show dataB 0 5 + discRep 0 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (1 / 5) (1 / 4) (-2 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(1 / 5), (1 / 4)]) (dataA 0 4) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![(-2 / 5), (-1 / 4)]) (dataB 0 4) ![(-2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(-2 / 5), (-1 / 2)] = (-3 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 20) ((((-3 : ℤ) : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [cz 5 (-2)]
    rw [show dataB 0 5 + discRep 0 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (1 / 5) (3 / 4) (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![(1 / 5), -(3 / 4)]) (dataA 0 4) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![(-2 / 5), -(-1 / 4)]) (dataB 0 4) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(-2 / 5), 0] = (-2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-2 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 20 ^ (9 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [cz 20 (9)]
    rw [show dataB 0 5 + discRep 0 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 0 (2 / 5) (1 / 4) (-2 / 5) (-1 / 4) τ]
    rw [R1 0 (α' := ![(2 / 5), (1 / 4)]) (dataA 0 5) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![(-2 / 5), (-1 / 4)]) (dataB 0 5) ![(-2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(-2 / 5), (-1 / 2)] = (-11 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-11 / 20) ((((9 : ℤ) : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 0 _ _ τ = zeta 5 * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [cz1 5]
    rw [show dataB 0 5 + discRep 0 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 0 (2 / 5) (3 / 4) (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![(2 / 5), -(3 / 4)]) (dataA 0 5) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![(-2 / 5), -(-1 / 4)]) (dataB 0 5) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(-2 / 5), 0] = (-4 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-4 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 0 _ _ τ = -zeta 20 * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [cz1n 20]
    rw [show dataB 0 5 + discRep 0 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (3 / 5) (1 / 4) (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(3 / 5), (1 / 4)]) (dataA 0 5) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![-(-2 / 5), (-1 / 4)]) (dataB 0 5) ![(2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(2 / 5), (-1 / 2)] = (21 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (21 / 20) (((1 : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 5 ^ (-1 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ
    rw [czn 5 (-1)]
    rw [show dataB 0 5 + discRep 0 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (3 / 5) (3 / 4) (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(3 / 5), -(3 / 4)]) (dataA 0 5) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 5) (β' := ![-(-2 / 5), -(-1 / 4)]) (dataB 0 5) ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 5) ![(2 / 5), 0] = (4 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (4 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [czn 20 (-7)]
    rw [show dataB 0 5 + discRep 0 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 0 (4 / 5) (1 / 4) (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(4 / 5), (1 / 4)]) (dataA 0 4) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![-(-2 / 5), (-1 / 4)]) (dataB 0 4) ![(2 / 5), (-1 / 2)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(2 / 5), (-1 / 2)] = (13 / 20) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (13 / 20) ((((-7 : ℤ) : ℝ) / ((20 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 0 _ _ τ = -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ
    rw [czn 5 (2)]
    rw [show dataB 0 5 + discRep 0 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (3 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 0 5 = ![(-2 / 5), (-1 / 4)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 0 (4 / 5) (3 / 4) (-2 / 5) (-1 / 4) hτ]
    rw [R1 0 (α' := ![-(4 / 5), -(3 / 4)]) (dataA 0 4) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 0 (dataA 0 4) (β' := ![-(-2 / 5), -(-1 / 4)]) (dataB 0 4) ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 0 (dataA 0 4) ![(2 / 5), 0] = (2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (2 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_1_0 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 1)) :
    match SLedgerEntry 1 0 p with
    | none => vth5 1 (dataB 1 0 + discRep 1 p) (-dataA 1 0) τ = 0
    | some (k, c) =>
      vth5 1 (dataB 1 0 + discRep 1 p) (-dataA 1 0) τ =
        c * vth5 1 (dataA 1 k) (dataB 1 k) τ := by
  fin_cases p
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 0 + discRep 1 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 6) (-1 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 6)]) ![0, (1 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 6)] (β' := ![-(-1 / 10), (-1 / 6)]) ![(-1 / 10), (-1 / 6)] ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 6)] ![(1 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 0 + discRep 1 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 2) (-1 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 2)]) ![0, (1 / 2)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 2)] (β' := ![-(-1 / 10), (-1 / 6)]) ![(-1 / 10), (-1 / 6)] ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 2)] ![(1 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 0 + discRep 1 (⟨0, by decide⟩, ⟨2, by decide⟩) = ![0, (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (5 / 6) (-1 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (5 / 6)]) ![0, (5 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (5 / 6)] (β' := ![-(-1 / 10), (-1 / 6)]) ![(-1 / 10), (-1 / 6)] ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (5 / 6)] ![(1 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [cz 30 (-1)]
    rw [show dataB 1 0 + discRep 1 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (1 / 5) (1 / 6) (-1 / 10) (-1 / 6) τ]
    rw [R1 1 (α' := ![(1 / 5), (1 / 6)]) (dataA 1 2) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![(-1 / 10), (-1 / 6)]) (dataB 1 2) ![(-1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![(-1 / 5), (-1 / 3)] = (-1 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 30) ((((-1 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 0 + discRep 1 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (1 / 5) (1 / 2) (-1 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(1 / 5), -(1 / 2)]) ![(1 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 5), (1 / 2)] (β' := ![(-1 / 10), -(-1 / 6)]) ![(-1 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [cz 5 (-1)]
    rw [show dataB 1 0 + discRep 1 (⟨1, by decide⟩, ⟨2, by decide⟩) = ![(1 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (1 / 5) (5 / 6) (-1 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(1 / 5), -(5 / 6)]) (dataA 1 2) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![(-1 / 10), -(-1 / 6)]) (dataB 1 2) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![(-1 / 5), 0] = (-1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [cz 30 (-7)]
    rw [show dataB 1 0 + discRep 1 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (2 / 5) (1 / 6) (-1 / 10) (-1 / 6) τ]
    rw [R1 1 (α' := ![(2 / 5), (1 / 6)]) (dataA 1 3) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![(-1 / 10), (-1 / 6)]) (dataB 1 3) ![(-1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![(-1 / 5), (-1 / 3)] = (-7 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-7 / 30) ((((-7 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 0 + discRep 1 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (2 / 5) (1 / 2) (-1 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(2 / 5), -(1 / 2)]) ![(2 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(2 / 5), (1 / 2)] (β' := ![(-1 / 10), -(-1 / 6)]) ![(-1 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(2 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [cz 5 (-2)]
    rw [show dataB 1 0 + discRep 1 (⟨2, by decide⟩, ⟨2, by decide⟩) = ![(2 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (2 / 5) (5 / 6) (-1 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(2 / 5), -(5 / 6)]) (dataA 1 3) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![(-1 / 10), -(-1 / 6)]) (dataB 1 3) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![(-1 / 5), 0] = (-2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-2 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = -zeta 6 * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [cz1n 6]
    rw [show dataB 1 0 + discRep 1 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (3 / 5) (1 / 6) (-1 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), (1 / 6)]) (dataA 1 3) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![-(-1 / 10), (-1 / 6)]) (dataB 1 3) ![0, (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![0, (-1 / 3)] = (1 / 6) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 6) (((1 : ℝ) / ((6 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 0 + discRep 1 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (3 / 5) (1 / 2) (-1 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(3 / 5), -(1 / 2)]) ![(3 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(3 / 5), (1 / 2)] (β' := ![(-1 / 10), -(-1 / 6)]) ![(-1 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(3 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -1 * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [cm1]
    rw [show dataB 1 0 + discRep 1 (⟨3, by decide⟩, ⟨2, by decide⟩) = ![(3 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (3 / 5) (5 / 6) (-1 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), -(5 / 6)]) (dataA 1 3) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![-(-1 / 10), -(-1 / 6)]) (dataB 1 3) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![0, 0] = 0 by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = -zeta 6 * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [cz1n 6]
    rw [show dataB 1 0 + discRep 1 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (4 / 5) (1 / 6) (-1 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), (1 / 6)]) (dataA 1 2) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![-(-1 / 10), (-1 / 6)]) (dataB 1 2) ![0, (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![0, (-1 / 3)] = (1 / 6) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 6) (((1 : ℝ) / ((6 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 0 + discRep 1 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (4 / 5) (1 / 2) (-1 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(4 / 5), -(1 / 2)]) ![(4 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(4 / 5), (1 / 2)] (β' := ![(-1 / 10), -(-1 / 6)]) ![(-1 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(4 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -1 * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [cm1]
    rw [show dataB 1 0 + discRep 1 (⟨4, by decide⟩, ⟨2, by decide⟩) = ![(4 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 0 = ![(-1 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (4 / 5) (5 / 6) (-1 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), -(5 / 6)]) (dataA 1 2) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![-(-1 / 10), -(-1 / 6)]) (dataB 1 2) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![0, 0] = 0 by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_1_1 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 1)) :
    match SLedgerEntry 1 1 p with
    | none => vth5 1 (dataB 1 1 + discRep 1 p) (-dataA 1 1) τ = 0
    | some (k, c) =>
      vth5 1 (dataB 1 1 + discRep 1 p) (-dataA 1 1) τ =
        c * vth5 1 (dataA 1 k) (dataB 1 k) τ := by
  fin_cases p
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 1 + discRep 1 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 6) (-3 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 6)]) ![0, (1 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 6)] (β' := ![-(-3 / 10), (-1 / 6)]) ![(-3 / 10), (-1 / 6)] ![(3 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![3, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 6)] ![(3 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 1 + discRep 1 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 2) (-3 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 2)]) ![0, (1 / 2)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 2)] (β' := ![-(-3 / 10), (-1 / 6)]) ![(-3 / 10), (-1 / 6)] ![(3 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![3, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 2)] ![(3 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 1 + discRep 1 (⟨0, by decide⟩, ⟨2, by decide⟩) = ![0, (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (5 / 6) (-3 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (5 / 6)]) ![0, (5 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (5 / 6)] (β' := ![-(-3 / 10), (-1 / 6)]) ![(-3 / 10), (-1 / 6)] ![(3 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![3, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (5 / 6)] ![(3 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [cz 30 (-7)]
    rw [show dataB 1 1 + discRep 1 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (1 / 5) (1 / 6) (-3 / 10) (-1 / 6) τ]
    rw [R1 1 (α' := ![(1 / 5), (1 / 6)]) (dataA 1 2) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![(-3 / 10), (-1 / 6)]) (dataB 1 2) ![(-2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![(-2 / 5), (-1 / 3)] = (-7 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-7 / 30) ((((-7 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 1 + discRep 1 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (1 / 5) (1 / 2) (-3 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(1 / 5), -(1 / 2)]) ![(1 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 5), (1 / 2)] (β' := ![(-3 / 10), -(-1 / 6)]) ![(-3 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [cz 5 (-2)]
    rw [show dataB 1 1 + discRep 1 (⟨1, by decide⟩, ⟨2, by decide⟩) = ![(1 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (1 / 5) (5 / 6) (-3 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(1 / 5), -(5 / 6)]) (dataA 1 2) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![(-3 / 10), -(-1 / 6)]) (dataB 1 2) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![(-2 / 5), 0] = (-2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-2 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [cz 30 (11)]
    rw [show dataB 1 1 + discRep 1 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (2 / 5) (1 / 6) (-3 / 10) (-1 / 6) τ]
    rw [R1 1 (α' := ![(2 / 5), (1 / 6)]) (dataA 1 3) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![(-3 / 10), (-1 / 6)]) (dataB 1 3) ![(-2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![(-2 / 5), (-1 / 3)] = (-19 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-19 / 30) ((((11 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 1 + discRep 1 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (2 / 5) (1 / 2) (-3 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(2 / 5), -(1 / 2)]) ![(2 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(2 / 5), (1 / 2)] (β' := ![(-3 / 10), -(-1 / 6)]) ![(-3 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(2 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [cz1 5]
    rw [show dataB 1 1 + discRep 1 (⟨2, by decide⟩, ⟨2, by decide⟩) = ![(2 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (2 / 5) (5 / 6) (-3 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(2 / 5), -(5 / 6)]) (dataA 1 3) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![(-3 / 10), -(-1 / 6)]) (dataB 1 3) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![(-2 / 5), 0] = (-4 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-4 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [czn 30 (-13)]
    rw [show dataB 1 1 + discRep 1 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (3 / 5) (1 / 6) (-3 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), (1 / 6)]) (dataA 1 3) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![-(-3 / 10), (-1 / 6)]) (dataB 1 3) ![(1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![(1 / 5), (-1 / 3)] = (17 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (17 / 30) ((((-13 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 1 + discRep 1 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (3 / 5) (1 / 2) (-3 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(3 / 5), -(1 / 2)]) ![(3 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(3 / 5), (1 / 2)] (β' := ![(-3 / 10), -(-1 / 6)]) ![(-3 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(3 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ
    rw [czn 5 (2)]
    rw [show dataB 1 1 + discRep 1 (⟨3, by decide⟩, ⟨2, by decide⟩) = ![(3 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (3 / 5) (5 / 6) (-3 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), -(5 / 6)]) (dataA 1 3) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 3) (β' := ![-(-3 / 10), -(-1 / 6)]) (dataB 1 3) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 3) ![(1 / 5), 0] = (2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (2 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [czn 30 (11)]
    rw [show dataB 1 1 + discRep 1 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (4 / 5) (1 / 6) (-3 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), (1 / 6)]) (dataA 1 2) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![-(-3 / 10), (-1 / 6)]) (dataB 1 2) ![(1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![(1 / 5), (-1 / 3)] = (11 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (11 / 30) ((((11 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 1 + discRep 1 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (4 / 5) (1 / 2) (-3 / 10) (-1 / 6) hτ
    rw [R1 1 (α' := ![(4 / 5), -(1 / 2)]) ![(4 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(4 / 5), (1 / 2)] (β' := ![(-3 / 10), -(-1 / 6)]) ![(-3 / 10), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(4 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -zeta 5 * vth5 1 (dataA 1 2) (dataB 1 2) τ
    rw [cz1n 5]
    rw [show dataB 1 1 + discRep 1 (⟨4, by decide⟩, ⟨2, by decide⟩) = ![(4 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 1 = ![(-3 / 10), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (4 / 5) (5 / 6) (-3 / 10) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), -(5 / 6)]) (dataA 1 2) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 2) (β' := ![-(-3 / 10), -(-1 / 6)]) (dataB 1 2) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 2) ![(1 / 5), 0] = (1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_1_2 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 1)) :
    match SLedgerEntry 1 2 p with
    | none => vth5 1 (dataB 1 2 + discRep 1 p) (-dataA 1 2) τ = 0
    | some (k, c) =>
      vth5 1 (dataB 1 2 + discRep 1 p) (-dataA 1 2) τ =
        c * vth5 1 (dataA 1 k) (dataB 1 k) τ := by
  fin_cases p
  · show vth5 1 _ _ τ = zeta 15 * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [cz1 15]
    rw [show dataB 1 2 + discRep 1 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![(1 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (1 / 10) (1 / 6) (-1 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(1 / 10), (1 / 6)]) (dataA 1 0) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![(-1 / 5), (-1 / 6)]) (dataB 1 0) ![(-1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(-1 / 5), (-1 / 3)] = (1 / 15) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 15) (((1 : ℝ) / ((15 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 2 + discRep 1 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![(1 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (1 / 10) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(1 / 10), -(1 / 2)]) ![(1 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 10), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 10 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [cz 10 (-1)]
    rw [show dataB 1 2 + discRep 1 (⟨0, by decide⟩, ⟨2, by decide⟩) = ![(1 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (1 / 10) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(1 / 10), -(5 / 6)]) (dataA 1 0) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![(-1 / 5), -(-1 / 6)]) (dataB 1 0) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(-1 / 5), 0] = (-1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 10) ((((-1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = zeta 15 ^ (-2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [cz 15 (-2)]
    rw [show dataB 1 2 + discRep 1 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(3 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (3 / 10) (1 / 6) (-1 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(3 / 10), (1 / 6)]) (dataA 1 1) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![(-1 / 5), (-1 / 6)]) (dataB 1 1) ![(-1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(-1 / 5), (-1 / 3)] = (-2 / 15) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-2 / 15) ((((-2 : ℤ) : ℝ) / ((15 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 2 + discRep 1 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(3 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (3 / 10) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(3 / 10), -(1 / 2)]) ![(3 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(3 / 10), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(3 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 10 ^ (-3 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [cz 10 (-3)]
    rw [show dataB 1 2 + discRep 1 (⟨1, by decide⟩, ⟨2, by decide⟩) = ![(3 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (3 / 10) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(3 / 10), -(5 / 6)]) (dataA 1 1) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![(-1 / 5), -(-1 / 6)]) (dataB 1 1) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(-1 / 5), 0] = (-3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 10) ((((-3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 2 + discRep 1 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(1 / 2), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 (1 / 2) (1 / 6) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-(1 / 2), (1 / 6)]) ![(1 / 2), (1 / 6)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 2), (1 / 6)] (β' := ![-(-1 / 5), (-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 2), (1 / 6)] ![(2 / 5), 0] = 1 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 1 (0 : ℝ) 1 1 (1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 2 + discRep 1 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(1 / 2), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 (1 / 2) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-(1 / 2), (1 / 2)]) ![(1 / 2), (1 / 2)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 2), (1 / 2)] (β' := ![-(-1 / 5), (-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 2), (1 / 2)] ![(2 / 5), 0] = 1 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 1 (0 : ℝ) 1 1 (1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 2 + discRep 1 (⟨2, by decide⟩, ⟨2, by decide⟩) = ![(1 / 2), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 (1 / 2) (5 / 6) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-(1 / 2), (5 / 6)]) ![(1 / 2), (5 / 6)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 2), (5 / 6)] (β' := ![-(-1 / 5), (-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 2), (5 / 6)] ![(2 / 5), 0] = 1 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 1 (0 : ℝ) 1 1 (1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 15 ^ (7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [czn 15 (7)]
    rw [show dataB 1 2 + discRep 1 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(7 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (7 / 10) (1 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(7 / 10), (1 / 6)]) (dataA 1 1) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![-(-1 / 5), (-1 / 6)]) (dataB 1 1) ![(1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(1 / 5), (-1 / 3)] = (7 / 15) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (7 / 15) ((((7 : ℤ) : ℝ) / ((15 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 2 + discRep 1 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(7 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (7 / 10) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(7 / 10), -(1 / 2)]) ![(7 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(7 / 10), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(7 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 10 ^ (3 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [czn 10 (3)]
    rw [show dataB 1 2 + discRep 1 (⟨3, by decide⟩, ⟨2, by decide⟩) = ![(7 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (7 / 10) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(7 / 10), -(5 / 6)]) (dataA 1 1) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![-(-1 / 5), -(-1 / 6)]) (dataB 1 1) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(1 / 5), 0] = (3 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 10) ((((3 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 15 ^ (4 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [czn 15 (4)]
    rw [show dataB 1 2 + discRep 1 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(9 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (9 / 10) (1 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(9 / 10), (1 / 6)]) (dataA 1 0) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![-(-1 / 5), (-1 / 6)]) (dataB 1 0) ![(1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(1 / 5), (-1 / 3)] = (4 / 15) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (4 / 15) ((((4 : ℤ) : ℝ) / ((15 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 2 + discRep 1 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(9 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (9 / 10) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(9 / 10), -(1 / 2)]) ![(9 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(9 / 10), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(9 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -zeta 10 * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [cz1n 10]
    rw [show dataB 1 2 + discRep 1 (⟨4, by decide⟩, ⟨2, by decide⟩) = ![(9 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 2 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (9 / 10) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(9 / 10), -(5 / 6)]) (dataA 1 0) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![-(-1 / 5), -(-1 / 6)]) (dataB 1 0) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(1 / 5), 0] = (1 / 10) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 10) (((1 : ℝ) / ((10 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_1_3 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 1)) :
    match SLedgerEntry 1 3 p with
    | none => vth5 1 (dataB 1 3 + discRep 1 p) (-dataA 1 3) τ = 0
    | some (k, c) =>
      vth5 1 (dataB 1 3 + discRep 1 p) (-dataA 1 3) τ =
        c * vth5 1 (dataA 1 k) (dataB 1 k) τ := by
  fin_cases p
  · show vth5 1 _ _ τ = zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [cz 30 (-1)]
    rw [show dataB 1 3 + discRep 1 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![(1 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (1 / 10) (1 / 6) (-2 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(1 / 10), (1 / 6)]) (dataA 1 0) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![(-2 / 5), (-1 / 6)]) (dataB 1 0) ![(-2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(-2 / 5), (-1 / 3)] = (-1 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 30) ((((-1 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 3 + discRep 1 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![(1 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (1 / 10) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(1 / 10), -(1 / 2)]) ![(1 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 10), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [cz 5 (-1)]
    rw [show dataB 1 3 + discRep 1 (⟨0, by decide⟩, ⟨2, by decide⟩) = ![(1 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (1 / 10) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(1 / 10), -(5 / 6)]) (dataA 1 0) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![(-2 / 5), -(-1 / 6)]) (dataB 1 0) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(-2 / 5), 0] = (-1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = zeta 30 ^ (-13 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [cz 30 (-13)]
    rw [show dataB 1 3 + discRep 1 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(3 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (3 / 10) (1 / 6) (-2 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(3 / 10), (1 / 6)]) (dataA 1 1) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![(-2 / 5), (-1 / 6)]) (dataB 1 1) ![(-2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(-2 / 5), (-1 / 3)] = (-13 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-13 / 30) ((((-13 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 3 + discRep 1 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(3 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (3 / 10) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(3 / 10), -(1 / 2)]) ![(3 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(3 / 10), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(3 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [cz 5 (2)]
    rw [show dataB 1 3 + discRep 1 (⟨1, by decide⟩, ⟨2, by decide⟩) = ![(3 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (3 / 10) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(3 / 10), -(5 / 6)]) (dataA 1 1) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![(-2 / 5), -(-1 / 6)]) (dataB 1 1) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(-2 / 5), 0] = (-3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-3 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 3 + discRep 1 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(1 / 2), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 (1 / 2) (1 / 6) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-(1 / 2), (1 / 6)]) ![(1 / 2), (1 / 6)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 2), (1 / 6)] (β' := ![-(-2 / 5), (-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 2), (1 / 6)] ![(4 / 5), 0] = 2 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 2 (0 : ℝ) 1 1 (2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 3 + discRep 1 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(1 / 2), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 (1 / 2) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-(1 / 2), (1 / 2)]) ![(1 / 2), (1 / 2)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 2), (1 / 2)] (β' := ![-(-2 / 5), (-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 2), (1 / 2)] ![(4 / 5), 0] = 2 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 2 (0 : ℝ) 1 1 (2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 3 + discRep 1 (⟨2, by decide⟩, ⟨2, by decide⟩) = ![(1 / 2), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 (1 / 2) (5 / 6) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-(1 / 2), (5 / 6)]) ![(1 / 2), (5 / 6)] ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 2), (5 / 6)] (β' := ![-(-2 / 5), (-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 2), (5 / 6)] ![(4 / 5), 0] = 2 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 2 (0 : ℝ) 1 1 (2) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 30 ^ (-7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [czn 30 (-7)]
    rw [show dataB 1 3 + discRep 1 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(7 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (7 / 10) (1 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(7 / 10), (1 / 6)]) (dataA 1 1) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![-(-2 / 5), (-1 / 6)]) (dataB 1 1) ![(2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(2 / 5), (-1 / 3)] = (23 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (23 / 30) ((((-7 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 3 + discRep 1 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(7 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (7 / 10) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(7 / 10), -(1 / 2)]) ![(7 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(7 / 10), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(7 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ
    rw [czn 5 (-2)]
    rw [show dataB 1 3 + discRep 1 (⟨3, by decide⟩, ⟨2, by decide⟩) = ![(7 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (7 / 10) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(7 / 10), -(5 / 6)]) (dataA 1 1) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 1) (β' := ![-(-2 / 5), -(-1 / 6)]) (dataB 1 1) ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 1) ![(2 / 5), 0] = (3 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (3 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [czn 30 (11)]
    rw [show dataB 1 3 + discRep 1 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(9 / 10), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (9 / 10) (1 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(9 / 10), (1 / 6)]) (dataA 1 0) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![-(-2 / 5), (-1 / 6)]) (dataB 1 0) ![(2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(2 / 5), (-1 / 3)] = (11 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (11 / 30) ((((11 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 3 + discRep 1 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(9 / 10), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (9 / 10) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(9 / 10), -(1 / 2)]) ![(9 / 10), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(9 / 10), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(9 / 10), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -zeta 5 * vth5 1 (dataA 1 0) (dataB 1 0) τ
    rw [cz1n 5]
    rw [show dataB 1 3 + discRep 1 (⟨4, by decide⟩, ⟨2, by decide⟩) = ![(9 / 10), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 3 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (9 / 10) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(9 / 10), -(5 / 6)]) (dataA 1 0) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 0) (β' := ![-(-2 / 5), -(-1 / 6)]) (dataB 1 0) ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 0) ![(2 / 5), 0] = (1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_1_4 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 1)) :
    match SLedgerEntry 1 4 p with
    | none => vth5 1 (dataB 1 4 + discRep 1 p) (-dataA 1 4) τ = 0
    | some (k, c) =>
      vth5 1 (dataB 1 4 + discRep 1 p) (-dataA 1 4) τ =
        c * vth5 1 (dataA 1 k) (dataB 1 k) τ := by
  fin_cases p
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 4 + discRep 1 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 6) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 6)]) ![0, (1 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 6)] (β' := ![-(-1 / 5), (-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 6)] ![(2 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 4 + discRep 1 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 2)]) ![0, (1 / 2)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 2)] (β' := ![-(-1 / 5), (-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 2)] ![(2 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 4 + discRep 1 (⟨0, by decide⟩, ⟨2, by decide⟩) = ![0, (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (5 / 6) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (5 / 6)]) ![0, (5 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (5 / 6)] (β' := ![-(-1 / 5), (-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (5 / 6)] ![(2 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [cz 30 (-1)]
    rw [show dataB 1 4 + discRep 1 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (1 / 5) (1 / 6) (-1 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(1 / 5), (1 / 6)]) (dataA 1 4) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![(-1 / 5), (-1 / 6)]) (dataB 1 4) ![(-1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(-1 / 5), (-1 / 3)] = (-1 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 30) ((((-1 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 4 + discRep 1 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (1 / 5) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(1 / 5), -(1 / 2)]) ![(1 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 5), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [cz 5 (-1)]
    rw [show dataB 1 4 + discRep 1 (⟨1, by decide⟩, ⟨2, by decide⟩) = ![(1 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (1 / 5) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(1 / 5), -(5 / 6)]) (dataA 1 4) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![(-1 / 5), -(-1 / 6)]) (dataB 1 4) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(-1 / 5), 0] = (-1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-1 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [cz 30 (-7)]
    rw [show dataB 1 4 + discRep 1 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (2 / 5) (1 / 6) (-1 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(2 / 5), (1 / 6)]) (dataA 1 5) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![(-1 / 5), (-1 / 6)]) (dataB 1 5) ![(-1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(-1 / 5), (-1 / 3)] = (-7 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-7 / 30) ((((-7 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 4 + discRep 1 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (2 / 5) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(2 / 5), -(1 / 2)]) ![(2 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(2 / 5), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(2 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [cz 5 (-2)]
    rw [show dataB 1 4 + discRep 1 (⟨2, by decide⟩, ⟨2, by decide⟩) = ![(2 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (2 / 5) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(2 / 5), -(5 / 6)]) (dataA 1 5) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![(-1 / 5), -(-1 / 6)]) (dataB 1 5) ![(-1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(-1 / 5), 0] = (-2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-2 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [czn 30 (-13)]
    rw [show dataB 1 4 + discRep 1 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (3 / 5) (1 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), (1 / 6)]) (dataA 1 5) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![-(-1 / 5), (-1 / 6)]) (dataB 1 5) ![(1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(1 / 5), (-1 / 3)] = (17 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (17 / 30) ((((-13 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 4 + discRep 1 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (3 / 5) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(3 / 5), -(1 / 2)]) ![(3 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(3 / 5), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(3 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [czn 5 (2)]
    rw [show dataB 1 4 + discRep 1 (⟨3, by decide⟩, ⟨2, by decide⟩) = ![(3 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (3 / 5) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), -(5 / 6)]) (dataA 1 5) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![-(-1 / 5), -(-1 / 6)]) (dataB 1 5) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(1 / 5), 0] = (2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (2 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [czn 30 (11)]
    rw [show dataB 1 4 + discRep 1 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (4 / 5) (1 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), (1 / 6)]) (dataA 1 4) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![-(-1 / 5), (-1 / 6)]) (dataB 1 4) ![(1 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(1 / 5), (-1 / 3)] = (11 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (11 / 30) ((((11 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 4 + discRep 1 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (4 / 5) (1 / 2) (-1 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(4 / 5), -(1 / 2)]) ![(4 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(4 / 5), (1 / 2)] (β' := ![(-1 / 5), -(-1 / 6)]) ![(-1 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(4 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -zeta 5 * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [cz1n 5]
    rw [show dataB 1 4 + discRep 1 (⟨4, by decide⟩, ⟨2, by decide⟩) = ![(4 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 4 = ![(-1 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (4 / 5) (5 / 6) (-1 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), -(5 / 6)]) (dataA 1 4) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![-(-1 / 5), -(-1 / 6)]) (dataB 1 4) ![(1 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![1, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(1 / 5), 0] = (1 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (1 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]

set_option linter.style.longLine false in
private lemma slrow_1_5 {τ : ℂ} (hτ : 0 < τ.im) (p : Fin 5 × Fin (detSecond 1)) :
    match SLedgerEntry 1 5 p with
    | none => vth5 1 (dataB 1 5 + discRep 1 p) (-dataA 1 5) τ = 0
    | some (k, c) =>
      vth5 1 (dataB 1 5 + discRep 1 p) (-dataA 1 5) τ =
        c * vth5 1 (dataA 1 k) (dataB 1 k) τ := by
  fin_cases p
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 5 + discRep 1 (⟨0, by decide⟩, ⟨0, by decide⟩) = ![0, (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 6) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 6)]) ![0, (1 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 6)] (β' := ![-(-2 / 5), (-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 6)] ![(4 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 5 + discRep 1 (⟨0, by decide⟩, ⟨1, by decide⟩) = ![0, (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (1 / 2)]) ![0, (1 / 2)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (1 / 2)] (β' := ![-(-2 / 5), (-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (1 / 2)] ![(4 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 5 + discRep 1 (⟨0, by decide⟩, ⟨2, by decide⟩) = ![0, (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3C 1 0 (5 / 6) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![-0, (5 / 6)]) ![0, (5 / 6)] ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![0, (5 / 6)] (β' := ![-(-2 / 5), (-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![(4 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![4, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![0, (5 / 6)] ![(4 / 5), 0] = 0 by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq 0 (0 : ℝ) 1 1 (0) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [cz 30 (-7)]
    rw [show dataB 1 5 + discRep 1 (⟨1, by decide⟩, ⟨0, by decide⟩) = ![(1 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (1 / 5) (1 / 6) (-2 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(1 / 5), (1 / 6)]) (dataA 1 4) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![(-2 / 5), (-1 / 6)]) (dataB 1 4) ![(-2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(-2 / 5), (-1 / 3)] = (-7 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-7 / 30) ((((-7 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 5 + discRep 1 (⟨1, by decide⟩, ⟨1, by decide⟩) = ![(1 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (1 / 5) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(1 / 5), -(1 / 2)]) ![(1 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(1 / 5), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(1 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [cz 5 (-2)]
    rw [show dataB 1 5 + discRep 1 (⟨1, by decide⟩, ⟨2, by decide⟩) = ![(1 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (1 / 5) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(1 / 5), -(5 / 6)]) (dataA 1 4) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![(-2 / 5), -(-1 / 6)]) (dataB 1 4) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(-2 / 5), 0] = (-2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-2 / 5) ((((-2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (0) (by norm_num)]
  · show vth5 1 _ _ τ = zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [cz 30 (11)]
    rw [show dataB 1 5 + discRep 1 (⟨2, by decide⟩, ⟨0, by decide⟩) = ![(2 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3one 1 (2 / 5) (1 / 6) (-2 / 5) (-1 / 6) τ]
    rw [R1 1 (α' := ![(2 / 5), (1 / 6)]) (dataA 1 5) ![0, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![(-2 / 5), (-1 / 6)]) (dataB 1 5) ![(-2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(-2 / 5), (-1 / 3)] = (-19 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-19 / 30) ((((11 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 5 + discRep 1 (⟨2, by decide⟩, ⟨1, by decide⟩) = ![(2 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (2 / 5) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(2 / 5), -(1 / 2)]) ![(2 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(2 / 5), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(2 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = zeta 5 * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [cz1 5]
    rw [show dataB 1 5 + discRep 1 (⟨2, by decide⟩, ⟨2, by decide⟩) = ![(2 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3negC 1 (2 / 5) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![(2 / 5), -(5 / 6)]) (dataA 1 5) ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![(-2 / 5), -(-1 / 6)]) (dataB 1 5) ![(-2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![(-2), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(-2 / 5), 0] = (-4 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (-4 / 5) (((1 : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 0 0 (-1) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 30 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [czn 30 (-1)]
    rw [show dataB 1 5 + discRep 1 (⟨3, by decide⟩, ⟨0, by decide⟩) = ![(3 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (3 / 5) (1 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), (1 / 6)]) (dataA 1 5) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![-(-2 / 5), (-1 / 6)]) (dataB 1 5) ![(2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(2 / 5), (-1 / 3)] = (29 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (29 / 30) ((((-1 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 5 + discRep 1 (⟨3, by decide⟩, ⟨1, by decide⟩) = ![(3 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (3 / 5) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(3 / 5), -(1 / 2)]) ![(3 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(3 / 5), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(3 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 5 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ
    rw [czn 5 (-1)]
    rw [show dataB 1 5 + discRep 1 (⟨3, by decide⟩, ⟨2, by decide⟩) = ![(3 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (3 / 5) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(3 / 5), -(5 / 6)]) (dataA 1 5) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 5) (β' := ![-(-2 / 5), -(-1 / 6)]) (dataB 1 5) ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 5) ![(2 / 5), 0] = (4 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (4 / 5) ((((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 1 _ _ τ = -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [czn 30 (-13)]
    rw [show dataB 1 5 + discRep 1 (⟨4, by decide⟩, ⟨0, by decide⟩) = ![(4 / 5), (1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3C 1 (4 / 5) (1 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), (1 / 6)]) (dataA 1 4) ![(-1), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![-(-2 / 5), (-1 / 6)]) (dataB 1 4) ![(2 / 5), (-1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 1] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(2 / 5), (-1 / 3)] = (17 / 30) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (17 / 30) ((((-13 : ℤ) : ℝ) / ((30 : ℕ) : ℝ)) : ℝ) 1 1 (1) (by norm_num)]
  · show vth5 1 _ _ τ = 0
    rw [show dataB 1 5 + discRep 1 (⟨4, by decide⟩, ⟨1, by decide⟩) = ![(4 / 5), (1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    have h := R3negC 1 (4 / 5) (1 / 2) (-2 / 5) (-1 / 6) hτ
    rw [R1 1 (α' := ![(4 / 5), -(1 / 2)]) ![(4 / 5), (1 / 2)] ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ] at h
    rw [R2 1 ![(4 / 5), (1 / 2)] (β' := ![(-2 / 5), -(-1 / 6)]) ![(-2 / 5), (-1 / 6)] ![0, (1 / 3)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![0, (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ] at h
    rw [show B5 1 ![(4 / 5), (1 / 2)] ![0, (1 / 3)] = (-1 / 2) by rw [B5_c]; norm_num [detSecond]] at h
    rw [← mul_assoc, coef_eq (-1 / 2) (0 : ℝ) 0 1 (-1) (by norm_num)] at h
    simp only [pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    linear_combination h / 2
  · show vth5 1 _ _ τ = -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ
    rw [czn 5 (2)]
    rw [show dataB 1 5 + discRep 1 (⟨4, by decide⟩, ⟨2, by decide⟩) = ![(4 / 5), (5 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]),
      show -dataA 1 5 = ![(-2 / 5), (-1 / 6)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [R3neg 1 (4 / 5) (5 / 6) (-2 / 5) (-1 / 6) hτ]
    rw [R1 1 (α' := ![-(4 / 5), -(5 / 6)]) (dataA 1 4) ![(-1), (-1)] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) _ hτ]
    rw [R2 1 (dataA 1 4) (β' := ![-(-2 / 5), -(-1 / 6)]) (dataB 1 4) ![(2 / 5), 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])
      ![2, 0] (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond]) hτ]
    rw [show B5 1 (dataA 1 4) ![(2 / 5), 0] = (2 / 5) by rw [B5_c]; norm_num [dataA, detSecond]]
    rw [← mul_assoc, coef_eq (2 / 5) ((((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℝ) 1 1 (0) (by norm_num)]
set_option linter.style.longLine false in
private lemma sumrow_0_0 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 0), vth5 0 (dataB 0 0 + discRep 0 p) (-dataA 0 0) τ =
      zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ + -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ := by
  have h00 : vth5 0 (dataB 0 0 + discRep 0 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = 0 := slrow_0_0 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h01 : vth5 0 (dataB 0 0 + discRep 0 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = 0 := slrow_0_0 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h10 : vth5 0 (dataB 0 0 + discRep 0 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_0 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h11 : vth5 0 (dataB 0 0 + discRep 0 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_0 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h20 : vth5 0 (dataB 0 0 + discRep 0 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_0 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h21 : vth5 0 (dataB 0 0 + discRep 0 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_0 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h30 : vth5 0 (dataB 0 0 + discRep 0 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_0 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h31 : vth5 0 (dataB 0 0 + discRep 0 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_0 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h40 : vth5 0 (dataB 0 0 + discRep 0 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_0 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h41 : vth5 0 (dataB 0 0 + discRep 0 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 0) τ = -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_0 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds0]
  simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  ring

set_option linter.style.longLine false in
private lemma sumrow_0_1 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 0), vth5 0 (dataB 0 1 + discRep 0 p) (-dataA 0 1) τ =
      zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ := by
  have h00 : vth5 0 (dataB 0 1 + discRep 0 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = 0 := slrow_0_1 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h01 : vth5 0 (dataB 0 1 + discRep 0 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = 0 := slrow_0_1 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h10 : vth5 0 (dataB 0 1 + discRep 0 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_1 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h11 : vth5 0 (dataB 0 1 + discRep 0 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_1 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h20 : vth5 0 (dataB 0 1 + discRep 0 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_1 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h21 : vth5 0 (dataB 0 1 + discRep 0 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_1 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h30 : vth5 0 (dataB 0 1 + discRep 0 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_1 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h31 : vth5 0 (dataB 0 1 + discRep 0 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ := slrow_0_1 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h40 : vth5 0 (dataB 0 1 + discRep 0 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_1 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h41 : vth5 0 (dataB 0 1 + discRep 0 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 1) τ = -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ := slrow_0_1 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds0]
  simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  ring

set_option linter.style.longLine false in
private lemma sumrow_0_2 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 0), vth5 0 (dataB 0 2 + discRep 0 p) (-dataA 0 2) τ =
      -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ + -zeta 10 * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ := by
  have h00 : vth5 0 (dataB 0 2 + discRep 0 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = 0 := slrow_0_2 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h01 : vth5 0 (dataB 0 2 + discRep 0 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = 0 := slrow_0_2 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h10 : vth5 0 (dataB 0 2 + discRep 0 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ := slrow_0_2 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h11 : vth5 0 (dataB 0 2 + discRep 0 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = 0 := slrow_0_2 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h20 : vth5 0 (dataB 0 2 + discRep 0 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = -zeta 10 * vth5 0 (dataA 0 0) (dataB 0 0) τ := slrow_0_2 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h21 : vth5 0 (dataB 0 2 + discRep 0 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = 0 := slrow_0_2 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h30 : vth5 0 (dataB 0 2 + discRep 0 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ := slrow_0_2 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h31 : vth5 0 (dataB 0 2 + discRep 0 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = 0 := slrow_0_2 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h40 : vth5 0 (dataB 0 2 + discRep 0 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ := slrow_0_2 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h41 : vth5 0 (dataB 0 2 + discRep 0 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 2) τ = 0 := slrow_0_2 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds0]
  simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  ring

set_option linter.style.longLine false in
private lemma sumrow_0_3 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 0), vth5 0 (dataB 0 3 + discRep 0 p) (-dataA 0 3) τ =
      -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ + -zeta 5 * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ := by
  have h00 : vth5 0 (dataB 0 3 + discRep 0 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = 0 := slrow_0_3 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h01 : vth5 0 (dataB 0 3 + discRep 0 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = 0 := slrow_0_3 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h10 : vth5 0 (dataB 0 3 + discRep 0 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ := slrow_0_3 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h11 : vth5 0 (dataB 0 3 + discRep 0 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = 0 := slrow_0_3 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h20 : vth5 0 (dataB 0 3 + discRep 0 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = -zeta 5 * vth5 0 (dataA 0 0) (dataB 0 0) τ := slrow_0_3 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h21 : vth5 0 (dataB 0 3 + discRep 0 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = 0 := slrow_0_3 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h30 : vth5 0 (dataB 0 3 + discRep 0 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ := slrow_0_3 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h31 : vth5 0 (dataB 0 3 + discRep 0 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = 0 := slrow_0_3 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h40 : vth5 0 (dataB 0 3 + discRep 0 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ := slrow_0_3 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h41 : vth5 0 (dataB 0 3 + discRep 0 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 3) τ = 0 := slrow_0_3 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds0]
  simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  ring

set_option linter.style.longLine false in
private lemma sumrow_0_4 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 0), vth5 0 (dataB 0 4 + discRep 0 p) (-dataA 0 4) τ =
      zeta 20 * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (9 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ + -zeta 5 * vth5 0 (dataA 0 4) (dataB 0 4) τ := by
  have h00 : vth5 0 (dataB 0 4 + discRep 0 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = 0 := slrow_0_4 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h01 : vth5 0 (dataB 0 4 + discRep 0 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = 0 := slrow_0_4 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h10 : vth5 0 (dataB 0 4 + discRep 0 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = zeta 20 * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_4 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h11 : vth5 0 (dataB 0 4 + discRep 0 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_4 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h20 : vth5 0 (dataB 0 4 + discRep 0 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_4 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h21 : vth5 0 (dataB 0 4 + discRep 0 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_4 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h30 : vth5 0 (dataB 0 4 + discRep 0 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_4 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h31 : vth5 0 (dataB 0 4 + discRep 0 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_4 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h40 : vth5 0 (dataB 0 4 + discRep 0 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = -(zeta 20 ^ (9 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_4 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h41 : vth5 0 (dataB 0 4 + discRep 0 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 4) τ = -zeta 5 * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_4 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds0]
  simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  ring

set_option linter.style.longLine false in
private lemma sumrow_0_5 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 0), vth5 0 (dataB 0 5 + discRep 0 p) (-dataA 0 5) τ =
      zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 20 ^ (9 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + zeta 5 * vth5 0 (dataA 0 5) (dataB 0 5) τ + -zeta 20 * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 5 ^ (-1 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ := by
  have h00 : vth5 0 (dataB 0 5 + discRep 0 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = 0 := slrow_0_5 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h01 : vth5 0 (dataB 0 5 + discRep 0 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = 0 := slrow_0_5 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h10 : vth5 0 (dataB 0 5 + discRep 0 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_5 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h11 : vth5 0 (dataB 0 5 + discRep 0 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_5 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h20 : vth5 0 (dataB 0 5 + discRep 0 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = zeta 20 ^ (9 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_5 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h21 : vth5 0 (dataB 0 5 + discRep 0 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = zeta 5 * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_5 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h30 : vth5 0 (dataB 0 5 + discRep 0 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = -zeta 20 * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_5 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h31 : vth5 0 (dataB 0 5 + discRep 0 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = -(zeta 5 ^ (-1 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ := slrow_0_5 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  have h40 : vth5 0 (dataB 0 5 + discRep 0 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_5 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 0)))
  have h41 : vth5 0 (dataB 0 5 + discRep 0 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0))))) (-dataA 0 5) τ = -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ := slrow_0_5 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 0)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds0]
  simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  ring

set_option linter.style.longLine false in
private lemma sumrow_1_0 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 1), vth5 1 (dataB 1 0 + discRep 1 p) (-dataA 1 0) τ =
      zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -zeta 6 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -1 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -zeta 6 * vth5 1 (dataA 1 2) (dataB 1 2) τ + -1 * vth5 1 (dataA 1 2) (dataB 1 2) τ := by
  have h00 : vth5 1 (dataB 1 0 + discRep 1 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = 0 := slrow_1_0 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h01 : vth5 1 (dataB 1 0 + discRep 1 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = 0 := slrow_1_0 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h02 : vth5 1 (dataB 1 0 + discRep 1 (((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = 0 := slrow_1_0 hτ ((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h10 : vth5 1 (dataB 1 0 + discRep 1 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_0 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h11 : vth5 1 (dataB 1 0 + discRep 1 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = 0 := slrow_1_0 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h12 : vth5 1 (dataB 1 0 + discRep 1 (((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_0 hτ ((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h20 : vth5 1 (dataB 1 0 + discRep 1 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_0 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h21 : vth5 1 (dataB 1 0 + discRep 1 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = 0 := slrow_1_0 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h22 : vth5 1 (dataB 1 0 + discRep 1 (((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_0 hτ ((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h30 : vth5 1 (dataB 1 0 + discRep 1 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = -zeta 6 * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_0 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h31 : vth5 1 (dataB 1 0 + discRep 1 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = 0 := slrow_1_0 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h32 : vth5 1 (dataB 1 0 + discRep 1 (((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = -1 * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_0 hτ ((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h40 : vth5 1 (dataB 1 0 + discRep 1 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = -zeta 6 * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_0 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h41 : vth5 1 (dataB 1 0 + discRep 1 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = 0 := slrow_1_0 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h42 : vth5 1 (dataB 1 0 + discRep 1 (((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 0) τ = -1 * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_0 hτ ((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds1]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42]
  ring

set_option linter.style.longLine false in
private lemma sumrow_1_1 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 1), vth5 1 (dataB 1 1 + discRep 1 p) (-dataA 1 1) τ =
      zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + zeta 5 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 2) (dataB 1 2) τ + -zeta 5 * vth5 1 (dataA 1 2) (dataB 1 2) τ := by
  have h00 : vth5 1 (dataB 1 1 + discRep 1 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = 0 := slrow_1_1 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h01 : vth5 1 (dataB 1 1 + discRep 1 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = 0 := slrow_1_1 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h02 : vth5 1 (dataB 1 1 + discRep 1 (((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = 0 := slrow_1_1 hτ ((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h10 : vth5 1 (dataB 1 1 + discRep 1 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_1 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h11 : vth5 1 (dataB 1 1 + discRep 1 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = 0 := slrow_1_1 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h12 : vth5 1 (dataB 1 1 + discRep 1 (((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_1 hτ ((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h20 : vth5 1 (dataB 1 1 + discRep 1 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_1 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h21 : vth5 1 (dataB 1 1 + discRep 1 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = 0 := slrow_1_1 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h22 : vth5 1 (dataB 1 1 + discRep 1 (((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = zeta 5 * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_1 hτ ((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h30 : vth5 1 (dataB 1 1 + discRep 1 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_1 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h31 : vth5 1 (dataB 1 1 + discRep 1 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = 0 := slrow_1_1 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h32 : vth5 1 (dataB 1 1 + discRep 1 (((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ := slrow_1_1 hτ ((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h40 : vth5 1 (dataB 1 1 + discRep 1 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_1 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h41 : vth5 1 (dataB 1 1 + discRep 1 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = 0 := slrow_1_1 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h42 : vth5 1 (dataB 1 1 + discRep 1 (((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 1) τ = -zeta 5 * vth5 1 (dataA 1 2) (dataB 1 2) τ := slrow_1_1 hτ ((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds1]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42]
  ring

set_option linter.style.longLine false in
private lemma sumrow_1_2 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 1), vth5 1 (dataB 1 2 + discRep 1 p) (-dataA 1 2) τ =
      zeta 15 * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 10 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 15 ^ (-2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + zeta 10 ^ (-3 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 15 ^ (7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 15 ^ (4 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ + -zeta 10 * vth5 1 (dataA 1 0) (dataB 1 0) τ := by
  have h00 : vth5 1 (dataB 1 2 + discRep 1 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = zeta 15 * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_2 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h01 : vth5 1 (dataB 1 2 + discRep 1 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = 0 := slrow_1_2 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h02 : vth5 1 (dataB 1 2 + discRep 1 (((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = zeta 10 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_2 hτ ((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h10 : vth5 1 (dataB 1 2 + discRep 1 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = zeta 15 ^ (-2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_2 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h11 : vth5 1 (dataB 1 2 + discRep 1 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = 0 := slrow_1_2 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h12 : vth5 1 (dataB 1 2 + discRep 1 (((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = zeta 10 ^ (-3 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_2 hτ ((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h20 : vth5 1 (dataB 1 2 + discRep 1 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = 0 := slrow_1_2 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h21 : vth5 1 (dataB 1 2 + discRep 1 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = 0 := slrow_1_2 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h22 : vth5 1 (dataB 1 2 + discRep 1 (((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = 0 := slrow_1_2 hτ ((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h30 : vth5 1 (dataB 1 2 + discRep 1 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = -(zeta 15 ^ (7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_2 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h31 : vth5 1 (dataB 1 2 + discRep 1 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = 0 := slrow_1_2 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h32 : vth5 1 (dataB 1 2 + discRep 1 (((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = -(zeta 10 ^ (3 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_2 hτ ((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h40 : vth5 1 (dataB 1 2 + discRep 1 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = -(zeta 15 ^ (4 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_2 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h41 : vth5 1 (dataB 1 2 + discRep 1 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = 0 := slrow_1_2 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h42 : vth5 1 (dataB 1 2 + discRep 1 (((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 2) τ = -zeta 10 * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_2 hτ ((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds1]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42]
  ring

set_option linter.style.longLine false in
private lemma sumrow_1_3 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 1), vth5 1 (dataB 1 3 + discRep 1 p) (-dataA 1 3) τ =
      zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 30 ^ (-13 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + zeta 5 ^ (2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 30 ^ (-7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ + -zeta 5 * vth5 1 (dataA 1 0) (dataB 1 0) τ := by
  have h00 : vth5 1 (dataB 1 3 + discRep 1 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_3 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h01 : vth5 1 (dataB 1 3 + discRep 1 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = 0 := slrow_1_3 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h02 : vth5 1 (dataB 1 3 + discRep 1 (((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_3 hτ ((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h10 : vth5 1 (dataB 1 3 + discRep 1 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = zeta 30 ^ (-13 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_3 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h11 : vth5 1 (dataB 1 3 + discRep 1 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = 0 := slrow_1_3 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h12 : vth5 1 (dataB 1 3 + discRep 1 (((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = zeta 5 ^ (2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_3 hτ ((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h20 : vth5 1 (dataB 1 3 + discRep 1 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = 0 := slrow_1_3 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h21 : vth5 1 (dataB 1 3 + discRep 1 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = 0 := slrow_1_3 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h22 : vth5 1 (dataB 1 3 + discRep 1 (((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = 0 := slrow_1_3 hτ ((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h30 : vth5 1 (dataB 1 3 + discRep 1 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = -(zeta 30 ^ (-7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_3 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h31 : vth5 1 (dataB 1 3 + discRep 1 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = 0 := slrow_1_3 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h32 : vth5 1 (dataB 1 3 + discRep 1 (((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = -(zeta 5 ^ (-2 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ := slrow_1_3 hτ ((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h40 : vth5 1 (dataB 1 3 + discRep 1 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_3 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h41 : vth5 1 (dataB 1 3 + discRep 1 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = 0 := slrow_1_3 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h42 : vth5 1 (dataB 1 3 + discRep 1 (((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 3) τ = -zeta 5 * vth5 1 (dataA 1 0) (dataB 1 0) τ := slrow_1_3 hτ ((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds1]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42]
  ring

set_option linter.style.longLine false in
private lemma sumrow_1_4 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 1), vth5 1 (dataB 1 4 + discRep 1 p) (-dataA 1 4) τ =
      zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ + -zeta 5 * vth5 1 (dataA 1 4) (dataB 1 4) τ := by
  have h00 : vth5 1 (dataB 1 4 + discRep 1 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = 0 := slrow_1_4 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h01 : vth5 1 (dataB 1 4 + discRep 1 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = 0 := slrow_1_4 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h02 : vth5 1 (dataB 1 4 + discRep 1 (((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = 0 := slrow_1_4 hτ ((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h10 : vth5 1 (dataB 1 4 + discRep 1 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_4 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h11 : vth5 1 (dataB 1 4 + discRep 1 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = 0 := slrow_1_4 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h12 : vth5 1 (dataB 1 4 + discRep 1 (((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_4 hτ ((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h20 : vth5 1 (dataB 1 4 + discRep 1 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_4 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h21 : vth5 1 (dataB 1 4 + discRep 1 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = 0 := slrow_1_4 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h22 : vth5 1 (dataB 1 4 + discRep 1 (((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_4 hτ ((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h30 : vth5 1 (dataB 1 4 + discRep 1 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_4 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h31 : vth5 1 (dataB 1 4 + discRep 1 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = 0 := slrow_1_4 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h32 : vth5 1 (dataB 1 4 + discRep 1 (((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_4 hτ ((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h40 : vth5 1 (dataB 1 4 + discRep 1 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_4 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h41 : vth5 1 (dataB 1 4 + discRep 1 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = 0 := slrow_1_4 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h42 : vth5 1 (dataB 1 4 + discRep 1 (((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 4) τ = -zeta 5 * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_4 hτ ((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds1]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42]
  ring

set_option linter.style.longLine false in
private lemma sumrow_1_5 {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ p : Fin 5 × Fin (detSecond 1), vth5 1 (dataB 1 5 + discRep 1 p) (-dataA 1 5) τ =
      zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + zeta 5 * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 5 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ := by
  have h00 : vth5 1 (dataB 1 5 + discRep 1 (((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = 0 := slrow_1_5 hτ ((0 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h01 : vth5 1 (dataB 1 5 + discRep 1 (((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = 0 := slrow_1_5 hτ ((0 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h02 : vth5 1 (dataB 1 5 + discRep 1 (((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = 0 := slrow_1_5 hτ ((0 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h10 : vth5 1 (dataB 1 5 + discRep 1 (((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_5 hτ ((1 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h11 : vth5 1 (dataB 1 5 + discRep 1 (((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = 0 := slrow_1_5 hτ ((1 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h12 : vth5 1 (dataB 1 5 + discRep 1 (((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_5 hτ ((1 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h20 : vth5 1 (dataB 1 5 + discRep 1 (((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_5 hτ ((2 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h21 : vth5 1 (dataB 1 5 + discRep 1 (((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = 0 := slrow_1_5 hτ ((2 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h22 : vth5 1 (dataB 1 5 + discRep 1 (((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = zeta 5 * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_5 hτ ((2 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h30 : vth5 1 (dataB 1 5 + discRep 1 (((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = -(zeta 30 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_5 hτ ((3 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h31 : vth5 1 (dataB 1 5 + discRep 1 (((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = 0 := slrow_1_5 hτ ((3 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h32 : vth5 1 (dataB 1 5 + discRep 1 (((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = -(zeta 5 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ := slrow_1_5 hτ ((3 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  have h40 : vth5 1 (dataB 1 5 + discRep 1 (((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_5 hτ ((4 : Fin 5), (⟨0, by decide⟩ : Fin (detSecond 1)))
  have h41 : vth5 1 (dataB 1 5 + discRep 1 (((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = 0 := slrow_1_5 hτ ((4 : Fin 5), (⟨1, by decide⟩ : Fin (detSecond 1)))
  have h42 : vth5 1 (dataB 1 5 + discRep 1 (((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1))))) (-dataA 1 5) τ = -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ := slrow_1_5 hτ ((4 : Fin 5), (⟨2, by decide⟩ : Fin (detSecond 1)))
  rw [Fintype.sum_prod_type, Fin.sum_univ_five]
  simp only [sum_ds1]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42]
  ring
set_option linter.style.longLine false in
private lemma Hrow_0_0 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (-1 / τ) 0 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ))) 0 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 0 (-1 / τ) * vth5 0 (dataA 0 0) (dataB 0 0) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 0 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ))
  rw [vth5_S 0 _ _ hτ, sumrow_0_0 hτ, show B5 0 (dataA 0 0) (dataB 0 0) = (0 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 0 : ℕ) : ℝ) = 10 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_0_0, M5C_0_1, M5C_0_2, M5C_0_3, M5C_0_4, M5C_0_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 0 (-1 / τ) = 1 / (2 * LerchSums.eta (-1 / τ)) from rfl, hS]
  rw [show multPref 0 2 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  rw [show multPref 0 3 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ + -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 2) (dataB 0 2) τ + ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 3) (dataB 0 3) τ)) := by
    rw [sqrt10_c]
    simp only [sq2_40, sq5_40, sin1_40, sin2_40]
    rw [u_zpow 40 10 36 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 40 5 32 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 40 10 4 (0) (by push_cast; field_simp; ring), u_zeta 40 5 8 (0) (by push_cast; field_simp; ring), u_e 40 0 (0 : ℝ) (0) (by push_cast; ring)]
    rw [I_40]
    linear_combination (((2 : ℂ) * uN 40 ^ 14 + (-2 : ℂ) * uN 40 ^ 18 + (-4 : ℂ) * uN 40 ^ 22 + (-1 : ℂ) * uN 40 ^ 24 + (1 : ℂ) * uN 40 ^ 28 + (2 : ℂ) * uN 40 ^ 32 + (-2 : ℂ) * uN 40 ^ 34 + (2 : ℂ) * uN 40 ^ 38 + (4 : ℂ) * uN 40 ^ 42 + (1 : ℂ) * uN 40 ^ 44 + (-2 : ℂ) * uN 40 ^ 46 + (-1 : ℂ) * uN 40 ^ 48 + (-2 : ℂ) * uN 40 ^ 50 + (-2 : ℂ) * uN 40 ^ 52 + (1 : ℂ) * uN 40 ^ 56 + (1 : ℂ) * uN 40 ^ 60 + (-1 : ℂ) * uN 40 ^ 64 + (2 : ℂ) * uN 40 ^ 66 + (1 : ℂ) * uN 40 ^ 68 + (2 : ℂ) * uN 40 ^ 70 + (2 : ℂ) * uN 40 ^ 72 + (-1 : ℂ) * uN 40 ^ 76 + (-1 : ℂ) * uN 40 ^ 80 + (4 : ℂ) * uN 40 ^ 82 + (4 : ℂ) * uN 40 ^ 86 + (-2 : ℂ) * uN 40 ^ 92 + (-1 : ℂ) * uN 40 ^ 96 + (1 : ℂ) * uN 40 ^ 100 + (-4 : ℂ) * uN 40 ^ 102 + (-4 : ℂ) * uN 40 ^ 106 + (2 : ℂ) * uN 40 ^ 112 + (2 : ℂ) * uN 40 ^ 116 + (-2 : ℂ) * uN 40 ^ 132 + (-2 : ℂ) * uN 40 ^ 136) * vth5 0 (dataA 0 2) (dataB 0 2) τ + ((2 : ℂ) * uN 40 ^ 18 + (-2 : ℂ) * uN 40 ^ 22 + (-4 : ℂ) * uN 40 ^ 26 + (-1 : ℂ) * uN 40 ^ 28 + (1 : ℂ) * uN 40 ^ 32 + (2 : ℂ) * uN 40 ^ 36 + (-2 : ℂ) * uN 40 ^ 38 + (6 : ℂ) * uN 40 ^ 46 + (1 : ℂ) * uN 40 ^ 48 + (4 : ℂ) * uN 40 ^ 50 + (-4 : ℂ) * uN 40 ^ 54 + (-3 : ℂ) * uN 40 ^ 56 + (-4 : ℂ) * uN 40 ^ 58 + (-2 : ℂ) * uN 40 ^ 60 + (2 : ℂ) * uN 40 ^ 62 + (2 : ℂ) * uN 40 ^ 64 + (-2 : ℂ) * uN 40 ^ 66 + (1 : ℂ) * uN 40 ^ 68 + (-4 : ℂ) * uN 40 ^ 70 + (4 : ℂ) * uN 40 ^ 74 + (3 : ℂ) * uN 40 ^ 76 + (8 : ℂ) * uN 40 ^ 78 + (2 : ℂ) * uN 40 ^ 80 + (4 : ℂ) * uN 40 ^ 82 + (-2 : ℂ) * uN 40 ^ 84 + (-4 : ℂ) * uN 40 ^ 88 + (-1 : ℂ) * uN 40 ^ 92 + (-1 : ℂ) * uN 40 ^ 96 + (-4 : ℂ) * uN 40 ^ 98 + (-2 : ℂ) * uN 40 ^ 100 + (-4 : ℂ) * uN 40 ^ 102 + (2 : ℂ) * uN 40 ^ 104 + (4 : ℂ) * uN 40 ^ 108 + (2 : ℂ) * uN 40 ^ 112 + (-2 : ℂ) * uN 40 ^ 128 + (-2 : ℂ) * uN 40 ^ 132) * vth5 0 (dataA 0 3) (dataB 0 3) τ) * phi40
  calc _ = X * ((1 * (1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 5 * vth5 0 (dataA 0 3) (dataB 0 3) τ + -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ + -zeta 10 * vth5 0 (dataA 0 2) (dataB 0 2) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 10 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((1 * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 2) (dataB 0 2) τ + ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 3) (dataB 0 3) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hη) hd) (mul_ne_zero (mul_ne_zero two_ne_zero hη) h5)]
        linear_combination (1 * (2 * LerchSums.eta τ)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_0_1 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (-1 / τ) 1 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ))) 1 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 1 (-1 / τ) * vth5 0 (dataA 0 1) (dataB 0 1) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 1 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ))
  rw [vth5_S 0 _ _ hτ, sumrow_0_1 hτ, show B5 0 (dataA 0 1) (dataB 0 1) = (0 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 0 : ℕ) : ℝ) = 10 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_1_0, M5C_1_1, M5C_1_2, M5C_1_3, M5C_1_4, M5C_1_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 1 (-1 / τ) = 1 / (2 * LerchSums.eta (-1 / τ)) from rfl, hS]
  rw [show multPref 0 2 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  rw [show multPref 0 3 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 2) (dataB 0 2) τ + -(((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ)) * 1 * vth5 0 (dataA 0 3) (dataB 0 3) τ)) := by
    rw [sqrt10_c]
    simp only [sq2_40, sq5_40, sin1_40, sin2_40]
    rw [u_zpow 40 10 12 (3) (0) (by push_cast; field_simp; ring), u_zpow 40 10 28 (-3) (-1) (by push_cast; field_simp; ring), u_zpow 40 5 16 (2) (0) (by push_cast; field_simp; ring), u_zpow 40 5 24 (-2) (-1) (by push_cast; field_simp; ring), u_e 40 0 (0 : ℝ) (0) (by push_cast; ring)]
    rw [I_40]
    linear_combination (((2 : ℂ) * uN 40 ^ 22 + (-2 : ℂ) * uN 40 ^ 26 + (-1 : ℂ) * uN 40 ^ 28 + (-4 : ℂ) * uN 40 ^ 30 + (1 : ℂ) * uN 40 ^ 32 + (2 : ℂ) * uN 40 ^ 36 + (-2 : ℂ) * uN 40 ^ 38 + (6 : ℂ) * uN 40 ^ 46 + (1 : ℂ) * uN 40 ^ 48 + (4 : ℂ) * uN 40 ^ 50 + (-3 : ℂ) * uN 40 ^ 56 + (-4 : ℂ) * uN 40 ^ 58 + (-2 : ℂ) * uN 40 ^ 60 + (-2 : ℂ) * uN 40 ^ 62 + (2 : ℂ) * uN 40 ^ 64 + (-2 : ℂ) * uN 40 ^ 66 + (1 : ℂ) * uN 40 ^ 68 + (-4 : ℂ) * uN 40 ^ 70 + (4 : ℂ) * uN 40 ^ 74 + (3 : ℂ) * uN 40 ^ 76 + (8 : ℂ) * uN 40 ^ 78 + (2 : ℂ) * uN 40 ^ 80 + (4 : ℂ) * uN 40 ^ 82 + (-2 : ℂ) * uN 40 ^ 84 + (-4 : ℂ) * uN 40 ^ 88 + (-1 : ℂ) * uN 40 ^ 92 + (-1 : ℂ) * uN 40 ^ 96 + (-4 : ℂ) * uN 40 ^ 98 + (-2 : ℂ) * uN 40 ^ 100 + (-4 : ℂ) * uN 40 ^ 102 + (2 : ℂ) * uN 40 ^ 104 + (4 : ℂ) * uN 40 ^ 108 + (2 : ℂ) * uN 40 ^ 112 + (-2 : ℂ) * uN 40 ^ 128 + (-2 : ℂ) * uN 40 ^ 132) * vth5 0 (dataA 0 2) (dataB 0 2) τ + ((1 : ℂ) * uN 40 ^ 24 + (-2 : ℂ) * uN 40 ^ 26 + (-1 : ℂ) * uN 40 ^ 28 + (2 : ℂ) * uN 40 ^ 30 + (-2 : ℂ) * uN 40 ^ 32 + (6 : ℂ) * uN 40 ^ 34 + (-2 : ℂ) * uN 40 ^ 38 + (-4 : ℂ) * uN 40 ^ 42 + (-1 : ℂ) * uN 40 ^ 44 + (2 : ℂ) * uN 40 ^ 46 + (1 : ℂ) * uN 40 ^ 48 + (-2 : ℂ) * uN 40 ^ 50 + (2 : ℂ) * uN 40 ^ 52 + (-4 : ℂ) * uN 40 ^ 54 + (-1 : ℂ) * uN 40 ^ 56 + (-1 : ℂ) * uN 40 ^ 60 + (4 : ℂ) * uN 40 ^ 62 + (1 : ℂ) * uN 40 ^ 64 + (2 : ℂ) * uN 40 ^ 66 + (-1 : ℂ) * uN 40 ^ 68 + (-2 : ℂ) * uN 40 ^ 70 + (-2 : ℂ) * uN 40 ^ 72 + (1 : ℂ) * uN 40 ^ 76 + (1 : ℂ) * uN 40 ^ 80 + (-4 : ℂ) * uN 40 ^ 82 + (-4 : ℂ) * uN 40 ^ 86 + (2 : ℂ) * uN 40 ^ 92 + (1 : ℂ) * uN 40 ^ 96 + (-1 : ℂ) * uN 40 ^ 100 + (4 : ℂ) * uN 40 ^ 102 + (4 : ℂ) * uN 40 ^ 106 + (-2 : ℂ) * uN 40 ^ 112 + (-2 : ℂ) * uN 40 ^ 116 + (2 : ℂ) * uN 40 ^ 132 + (2 : ℂ) * uN 40 ^ 136) * vth5 0 (dataA 0 3) (dataB 0 3) τ) * phi40
  calc _ = X * ((1 * (1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 2) (dataB 0 2) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 10 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((1 * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 2) (dataB 0 2) τ + -(((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ)) * 1 * vth5 0 (dataA 0 3) (dataB 0 3) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hη) hd) (mul_ne_zero (mul_ne_zero two_ne_zero hη) h5)]
        linear_combination (1 * (2 * LerchSums.eta τ)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_0_2 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (-1 / τ) 2 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ))) 2 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 2 (-1 / τ) * vth5 0 (dataA 0 2) (dataB 0 2) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 2 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ))
  rw [vth5_S 0 _ _ hτ, sumrow_0_2 hτ, show B5 0 (dataA 0 2) (dataB 0 2) = (0 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 0 : ℕ) : ℝ) = 10 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_2_0, M5C_2_1, M5C_2_2, M5C_2_3, M5C_2_4, M5C_2_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 2 (-1 / τ) = 1 / (2 * LerchSums.eta (-1 / τ)) from rfl, hS]
  rw [show multPref 0 0 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  rw [show multPref 0 1 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (-(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ + -zeta 10 * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 1 * vth5 0 (dataA 0 0) (dataB 0 0) τ + ((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 1 * vth5 0 (dataA 0 1) (dataB 0 1) τ)) := by
    rw [sqrt10_c]
    simp only [sq2_40, sq5_40, sin1_40, sin2_40]
    rw [u_zpow 40 10 12 (3) (0) (by push_cast; field_simp; ring), u_zpow 40 10 28 (-3) (-1) (by push_cast; field_simp; ring), u_zpow 40 10 36 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 40 10 4 (0) (by push_cast; field_simp; ring), u_e 40 0 (0 : ℝ) (0) (by push_cast; ring)]
    rw [I_40]
    linear_combination (((1 : ℂ) * uN 40 ^ 14 + (-1 : ℂ) * uN 40 ^ 18 + (-2 : ℂ) * uN 40 ^ 22 + (-1 / 2 : ℂ) * uN 40 ^ 24 + (1 / 2 : ℂ) * uN 40 ^ 28 + (1 : ℂ) * uN 40 ^ 32 + (-1 : ℂ) * uN 40 ^ 34 + (1 : ℂ) * uN 40 ^ 38 + (2 : ℂ) * uN 40 ^ 42 + (1 / 2 : ℂ) * uN 40 ^ 44 + (-1 : ℂ) * uN 40 ^ 46 + (-1 / 2 : ℂ) * uN 40 ^ 48 + (-1 : ℂ) * uN 40 ^ 50 + (-1 : ℂ) * uN 40 ^ 52 + (1 / 2 : ℂ) * uN 40 ^ 56 + (1 / 2 : ℂ) * uN 40 ^ 60 + (-1 / 2 : ℂ) * uN 40 ^ 64 + (1 : ℂ) * uN 40 ^ 66 + (1 / 2 : ℂ) * uN 40 ^ 68 + (1 : ℂ) * uN 40 ^ 70 + (1 : ℂ) * uN 40 ^ 72 + (-1 / 2 : ℂ) * uN 40 ^ 76 + (-1 / 2 : ℂ) * uN 40 ^ 80 + (2 : ℂ) * uN 40 ^ 82 + (2 : ℂ) * uN 40 ^ 86 + (-1 : ℂ) * uN 40 ^ 92 + (-1 / 2 : ℂ) * uN 40 ^ 96 + (1 / 2 : ℂ) * uN 40 ^ 100 + (-2 : ℂ) * uN 40 ^ 102 + (-2 : ℂ) * uN 40 ^ 106 + (1 : ℂ) * uN 40 ^ 112 + (1 : ℂ) * uN 40 ^ 116 + (-1 : ℂ) * uN 40 ^ 132 + (-1 : ℂ) * uN 40 ^ 136) * vth5 0 (dataA 0 0) (dataB 0 0) τ + ((1 : ℂ) * uN 40 ^ 22 + (-1 : ℂ) * uN 40 ^ 26 + (-1 / 2 : ℂ) * uN 40 ^ 28 + (-2 : ℂ) * uN 40 ^ 30 + (1 / 2 : ℂ) * uN 40 ^ 32 + (1 : ℂ) * uN 40 ^ 36 + (-1 : ℂ) * uN 40 ^ 38 + (3 : ℂ) * uN 40 ^ 46 + (1 / 2 : ℂ) * uN 40 ^ 48 + (2 : ℂ) * uN 40 ^ 50 + (-3 / 2 : ℂ) * uN 40 ^ 56 + (-2 : ℂ) * uN 40 ^ 58 + (-1 : ℂ) * uN 40 ^ 60 + (-1 : ℂ) * uN 40 ^ 62 + (1 : ℂ) * uN 40 ^ 64 + (-1 : ℂ) * uN 40 ^ 66 + (1 / 2 : ℂ) * uN 40 ^ 68 + (-2 : ℂ) * uN 40 ^ 70 + (2 : ℂ) * uN 40 ^ 74 + (3 / 2 : ℂ) * uN 40 ^ 76 + (4 : ℂ) * uN 40 ^ 78 + (1 : ℂ) * uN 40 ^ 80 + (2 : ℂ) * uN 40 ^ 82 + (-1 : ℂ) * uN 40 ^ 84 + (-2 : ℂ) * uN 40 ^ 88 + (-1 / 2 : ℂ) * uN 40 ^ 92 + (-1 / 2 : ℂ) * uN 40 ^ 96 + (-2 : ℂ) * uN 40 ^ 98 + (-1 : ℂ) * uN 40 ^ 100 + (-2 : ℂ) * uN 40 ^ 102 + (1 : ℂ) * uN 40 ^ 104 + (2 : ℂ) * uN 40 ^ 108 + (1 : ℂ) * uN 40 ^ 112 + (-1 : ℂ) * uN 40 ^ 128 + (-1 : ℂ) * uN 40 ^ 132) * vth5 0 (dataA 0 1) (dataB 0 1) τ) * phi40
  calc _ = X * ((1 * (1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (-(zeta 10 ^ (3 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ + -zeta 10 * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 10 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 10 ^ (-3 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 10 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((1 * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 1 * vth5 0 (dataA 0 0) (dataB 0 0) τ + ((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 1 * vth5 0 (dataA 0 1) (dataB 0 1) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hη) hd) (mul_ne_zero (mul_ne_zero two_ne_zero hη) h5)]
        linear_combination (1 * (2 * LerchSums.eta τ)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_0_3 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (-1 / τ) 3 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ))) 3 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 3 (-1 / τ) * vth5 0 (dataA 0 3) (dataB 0 3) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 3 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ))
  rw [vth5_S 0 _ _ hτ, sumrow_0_3 hτ, show B5 0 (dataA 0 3) (dataB 0 3) = (0 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 0 : ℕ) : ℝ) = 10 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_3_0, M5C_3_1, M5C_3_2, M5C_3_3, M5C_3_4, M5C_3_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 3 (-1 / τ) = 1 / (2 * LerchSums.eta (-1 / τ)) from rfl, hS]
  rw [show multPref 0 0 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  rw [show multPref 0 1 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (-(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ + -zeta 5 * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 1 * vth5 0 (dataA 0 0) (dataB 0 0) τ + -(((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) * 1 * vth5 0 (dataA 0 1) (dataB 0 1) τ)) := by
    rw [sqrt10_c]
    simp only [sq2_40, sq5_40, sin1_40, sin2_40]
    rw [u_zpow 40 5 16 (2) (0) (by push_cast; field_simp; ring), u_zpow 40 5 24 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 40 5 32 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 40 5 8 (0) (by push_cast; field_simp; ring), u_e 40 0 (0 : ℝ) (0) (by push_cast; ring)]
    rw [I_40]
    linear_combination (((1 : ℂ) * uN 40 ^ 18 + (-1 : ℂ) * uN 40 ^ 22 + (-2 : ℂ) * uN 40 ^ 26 + (-1 / 2 : ℂ) * uN 40 ^ 28 + (1 / 2 : ℂ) * uN 40 ^ 32 + (1 : ℂ) * uN 40 ^ 36 + (-1 : ℂ) * uN 40 ^ 38 + (3 : ℂ) * uN 40 ^ 46 + (1 / 2 : ℂ) * uN 40 ^ 48 + (2 : ℂ) * uN 40 ^ 50 + (-2 : ℂ) * uN 40 ^ 54 + (-3 / 2 : ℂ) * uN 40 ^ 56 + (-2 : ℂ) * uN 40 ^ 58 + (-1 : ℂ) * uN 40 ^ 60 + (1 : ℂ) * uN 40 ^ 62 + (1 : ℂ) * uN 40 ^ 64 + (-1 : ℂ) * uN 40 ^ 66 + (1 / 2 : ℂ) * uN 40 ^ 68 + (-2 : ℂ) * uN 40 ^ 70 + (2 : ℂ) * uN 40 ^ 74 + (3 / 2 : ℂ) * uN 40 ^ 76 + (4 : ℂ) * uN 40 ^ 78 + (1 : ℂ) * uN 40 ^ 80 + (2 : ℂ) * uN 40 ^ 82 + (-1 : ℂ) * uN 40 ^ 84 + (-2 : ℂ) * uN 40 ^ 88 + (-1 / 2 : ℂ) * uN 40 ^ 92 + (-1 / 2 : ℂ) * uN 40 ^ 96 + (-2 : ℂ) * uN 40 ^ 98 + (-1 : ℂ) * uN 40 ^ 100 + (-2 : ℂ) * uN 40 ^ 102 + (1 : ℂ) * uN 40 ^ 104 + (2 : ℂ) * uN 40 ^ 108 + (1 : ℂ) * uN 40 ^ 112 + (-1 : ℂ) * uN 40 ^ 128 + (-1 : ℂ) * uN 40 ^ 132) * vth5 0 (dataA 0 0) (dataB 0 0) τ + ((1 / 2 : ℂ) * uN 40 ^ 24 + (-1 : ℂ) * uN 40 ^ 26 + (-1 / 2 : ℂ) * uN 40 ^ 28 + (1 : ℂ) * uN 40 ^ 30 + (-1 : ℂ) * uN 40 ^ 32 + (3 : ℂ) * uN 40 ^ 34 + (-1 : ℂ) * uN 40 ^ 38 + (-2 : ℂ) * uN 40 ^ 42 + (-1 / 2 : ℂ) * uN 40 ^ 44 + (1 : ℂ) * uN 40 ^ 46 + (1 / 2 : ℂ) * uN 40 ^ 48 + (-1 : ℂ) * uN 40 ^ 50 + (1 : ℂ) * uN 40 ^ 52 + (-2 : ℂ) * uN 40 ^ 54 + (-1 / 2 : ℂ) * uN 40 ^ 56 + (-1 / 2 : ℂ) * uN 40 ^ 60 + (2 : ℂ) * uN 40 ^ 62 + (1 / 2 : ℂ) * uN 40 ^ 64 + (1 : ℂ) * uN 40 ^ 66 + (-1 / 2 : ℂ) * uN 40 ^ 68 + (-1 : ℂ) * uN 40 ^ 70 + (-1 : ℂ) * uN 40 ^ 72 + (1 / 2 : ℂ) * uN 40 ^ 76 + (1 / 2 : ℂ) * uN 40 ^ 80 + (-2 : ℂ) * uN 40 ^ 82 + (-2 : ℂ) * uN 40 ^ 86 + (1 : ℂ) * uN 40 ^ 92 + (1 / 2 : ℂ) * uN 40 ^ 96 + (-1 / 2 : ℂ) * uN 40 ^ 100 + (2 : ℂ) * uN 40 ^ 102 + (2 : ℂ) * uN 40 ^ 106 + (-1 : ℂ) * uN 40 ^ 112 + (-1 : ℂ) * uN 40 ^ 116 + (1 : ℂ) * uN 40 ^ 132 + (1 : ℂ) * uN 40 ^ 136) * vth5 0 (dataA 0 1) (dataB 0 1) τ) * phi40
  calc _ = X * ((1 * (1 * I * cexp (2 * π * I * (((0 : ℝ)) : ℂ)) * (-(zeta 5 ^ (-2 : ℤ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ + -zeta 5 * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 0) (dataB 0 0) τ + zeta 5 ^ (2 : ℤ) * vth5 0 (dataA 0 1) (dataB 0 1) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 10 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((1 * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 1 * vth5 0 (dataA 0 0) (dataB 0 0) τ + -(((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) * 1 * vth5 0 (dataA 0 1) (dataB 0 1) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hη) hd) (mul_ne_zero (mul_ne_zero two_ne_zero hη) h5)]
        linear_combination (1 * (2 * LerchSums.eta τ)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_0_4 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (-1 / τ) 4 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ))) 4 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 4 (-1 / τ) * vth5 0 (dataA 0 4) (dataB 0 4) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 4 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ))
  rw [vth5_S 0 _ _ hτ, sumrow_0_4 hτ, show B5 0 (dataA 0 4) (dataB 0 4) = (-1 / 8 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 0 : ℕ) : ℝ) = 10 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_4_0, M5C_4_1, M5C_4_2, M5C_4_3, M5C_4_4, M5C_4_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 4 (-1 / τ) = zeta 8 / (2 * LerchSums.eta (-1 / τ)) from rfl, hS]
  rw [show multPref 0 4 τ = zeta 8 / (2 * LerchSums.eta τ) from rfl]
  rw [show multPref 0 5 τ = zeta 8 / (2 * LerchSums.eta τ) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((-1 / 8 : ℝ)) : ℂ)) * (zeta 20 * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (9 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ + -zeta 5 * vth5 0 (dataA 0 4) (dataB 0 4) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 4) (dataB 0 4) τ + ((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 5) (dataB 0 5) τ)) := by
    rw [sqrt10_c]
    simp only [sq2_40, sq5_40, sin1_40, sin2_40]
    rw [u_zpow 40 20 18 (9) (0) (by push_cast; field_simp; ring), u_zpow 40 20 26 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 40 20 34 (-3) (-1) (by push_cast; field_simp; ring), u_zpow 40 5 16 (2) (0) (by push_cast; field_simp; ring), u_zpow 40 5 24 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 40 5 32 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 40 20 2 (0) (by push_cast; field_simp; ring), u_zeta 40 5 8 (0) (by push_cast; field_simp; ring), u_e 40 35 (-1 / 8 : ℝ) (-1) (by push_cast; ring)]
    rw [I_40]
    linear_combination (((-1 : ℂ) * uN 40 ^ 23 + (1 : ℂ) * uN 40 ^ 27 + (2 : ℂ) * uN 40 ^ 31 + (1 : ℂ) * uN 40 ^ 43 + (-1 : ℂ) * uN 40 ^ 47 + (-2 : ℂ) * uN 40 ^ 51 + (2 : ℂ) * uN 40 ^ 59 + (2 : ℂ) * uN 40 ^ 63 + (-2 : ℂ) * uN 40 ^ 79 + (-2 : ℂ) * uN 40 ^ 83) * vth5 0 (dataA 0 4) (dataB 0 4) τ + ((-1 : ℂ) * uN 40 ^ 19 + (1 : ℂ) * uN 40 ^ 23 + (2 : ℂ) * uN 40 ^ 27 + (1 : ℂ) * uN 40 ^ 39 + (-1 : ℂ) * uN 40 ^ 43 + (-2 : ℂ) * uN 40 ^ 47 + (-1 : ℂ) * uN 40 ^ 49 + (1 : ℂ) * uN 40 ^ 51 + (1 : ℂ) * uN 40 ^ 53 + (1 : ℂ) * uN 40 ^ 55 + (2 : ℂ) * uN 40 ^ 57 + (-1 : ℂ) * uN 40 ^ 59 + (1 : ℂ) * uN 40 ^ 61 + (1 : ℂ) * uN 40 ^ 63 + (-1 : ℂ) * uN 40 ^ 65 + (2 : ℂ) * uN 40 ^ 67 + (-2 : ℂ) * uN 40 ^ 69 + (-2 : ℂ) * uN 40 ^ 75 + (-2 : ℂ) * uN 40 ^ 79 + (2 : ℂ) * uN 40 ^ 85 + (-2 : ℂ) * uN 40 ^ 87 + (2 : ℂ) * uN 40 ^ 89 + (-2 : ℂ) * uN 40 ^ 91 + (2 : ℂ) * uN 40 ^ 95 + (-2 : ℂ) * uN 40 ^ 97 + (2 : ℂ) * uN 40 ^ 99 + (-2 : ℂ) * uN 40 ^ 101) * vth5 0 (dataA 0 5) (dataB 0 5) τ) * phi40
  calc _ = X * ((zeta 8 * (1 * I * cexp (2 * π * I * (((-1 / 8 : ℝ)) : ℂ)) * (zeta 20 * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 5 ^ (-1 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (9 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ + -zeta 5 * vth5 0 (dataA 0 4) (dataB 0 4) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 10 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((zeta 8 * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 4) (dataB 0 4) τ + ((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 5) (dataB 0 5) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hη) hd) (mul_ne_zero (mul_ne_zero two_ne_zero hη) h5)]
        linear_combination (zeta 8 * (2 * LerchSums.eta τ)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_0_5 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (-1 / τ) 5 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ))) 5 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 5 (-1 / τ) * vth5 0 (dataA 0 5) (dataB 0 5) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 5 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ))
  rw [vth5_S 0 _ _ hτ, sumrow_0_5 hτ, show B5 0 (dataA 0 5) (dataB 0 5) = (-1 / 8 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 0 : ℕ) : ℝ) = 10 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_5_0, M5C_5_1, M5C_5_2, M5C_5_3, M5C_5_4, M5C_5_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 5 (-1 / τ) = zeta 8 / (2 * LerchSums.eta (-1 / τ)) from rfl, hS]
  rw [show multPref 0 4 τ = zeta 8 / (2 * LerchSums.eta τ) from rfl]
  rw [show multPref 0 5 τ = zeta 8 / (2 * LerchSums.eta τ) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((-1 / 8 : ℝ)) : ℂ)) * (zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 20 ^ (9 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + zeta 5 * vth5 0 (dataA 0 5) (dataB 0 5) τ + -zeta 20 * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 5 ^ (-1 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 4) (dataB 0 4) τ + -((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 5) (dataB 0 5) τ)) := by
    rw [sqrt10_c]
    simp only [sq2_40, sq5_40, sin1_40, sin2_40]
    rw [u_zpow 40 20 18 (9) (0) (by push_cast; field_simp; ring), u_zpow 40 20 26 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 40 20 34 (-3) (-1) (by push_cast; field_simp; ring), u_zpow 40 5 16 (2) (0) (by push_cast; field_simp; ring), u_zpow 40 5 24 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 40 5 32 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 40 20 2 (0) (by push_cast; field_simp; ring), u_zeta 40 5 8 (0) (by push_cast; field_simp; ring), u_e 40 35 (-1 / 8 : ℝ) (-1) (by push_cast; ring)]
    rw [I_40]
    linear_combination (((-1 : ℂ) * uN 40 ^ 19 + (1 : ℂ) * uN 40 ^ 23 + (2 : ℂ) * uN 40 ^ 27 + (1 : ℂ) * uN 40 ^ 39 + (-1 : ℂ) * uN 40 ^ 43 + (-2 : ℂ) * uN 40 ^ 47 + (-1 : ℂ) * uN 40 ^ 49 + (1 : ℂ) * uN 40 ^ 51 + (1 : ℂ) * uN 40 ^ 53 + (1 : ℂ) * uN 40 ^ 55 + (2 : ℂ) * uN 40 ^ 57 + (-1 : ℂ) * uN 40 ^ 59 + (1 : ℂ) * uN 40 ^ 61 + (1 : ℂ) * uN 40 ^ 63 + (-1 : ℂ) * uN 40 ^ 65 + (2 : ℂ) * uN 40 ^ 67 + (-2 : ℂ) * uN 40 ^ 69 + (-2 : ℂ) * uN 40 ^ 75 + (-2 : ℂ) * uN 40 ^ 79 + (2 : ℂ) * uN 40 ^ 85 + (-2 : ℂ) * uN 40 ^ 87 + (2 : ℂ) * uN 40 ^ 89 + (-2 : ℂ) * uN 40 ^ 91 + (2 : ℂ) * uN 40 ^ 95 + (-2 : ℂ) * uN 40 ^ 97 + (2 : ℂ) * uN 40 ^ 99 + (-2 : ℂ) * uN 40 ^ 101) * vth5 0 (dataA 0 4) (dataB 0 4) τ + ((1 : ℂ) * uN 40 ^ 23 + (-1 : ℂ) * uN 40 ^ 27 + (-2 : ℂ) * uN 40 ^ 31 + (-1 : ℂ) * uN 40 ^ 43 + (1 : ℂ) * uN 40 ^ 47 + (2 : ℂ) * uN 40 ^ 51 + (-2 : ℂ) * uN 40 ^ 59 + (-2 : ℂ) * uN 40 ^ 63 + (2 : ℂ) * uN 40 ^ 79 + (2 : ℂ) * uN 40 ^ 83) * vth5 0 (dataA 0 5) (dataB 0 5) τ) * phi40
  calc _ = X * ((zeta 8 * (1 * I * cexp (2 * π * I * (((-1 / 8 : ℝ)) : ℂ)) * (zeta 20 ^ (-3 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 5 ^ (-2 : ℤ) * vth5 0 (dataA 0 4) (dataB 0 4) τ + zeta 20 ^ (9 : ℤ) * vth5 0 (dataA 0 5) (dataB 0 5) τ + zeta 5 * vth5 0 (dataA 0 5) (dataB 0 5) τ + -zeta 20 * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 5 ^ (-1 : ℤ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ + -(zeta 20 ^ (-7 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 10 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((zeta 8 * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 4) (dataB 0 4) τ + -((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 0 (dataA 0 5) (dataB 0 5) τ))) / (2 * LerchSums.eta τ * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hη) hd) (mul_ne_zero (mul_ne_zero two_ne_zero hη) h5)]
        linear_combination (zeta 8 * (2 * LerchSums.eta τ)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_1_0 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (-1 / τ) 0 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ))) 0 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  have hF := (f_triple hτ).2
  have hf0 : LerchSums.eta (-1 / τ / 2) = sqrtBranch (-I * τ) * (((Real.sqrt 2 : ℝ) : ℂ) * LerchSums.eta (2 * τ)) := by
    have := congrFun hF 0; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]; ring
  have hf1 : LerchSums.eta ((-1 / τ + 1) / 2) = sqrtBranch (-I * τ) * LerchSums.eta ((τ + 1) / 2) := by
    have := congrFun hF 1; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]
  have hf2 : LerchSums.eta (2 * (-1 / τ)) = sqrtBranch (-I * τ) * (LerchSums.eta (τ / 2) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    have := congrFun hF 2; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul, inv_sqrt2_c]; ring
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 15 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 0 (-1 / τ) * vth5 1 (dataA 1 0) (dataB 1 0) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 0 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ))
  rw [vth5_S 1 _ _ hτ, sumrow_1_0 hτ, show B5 1 (dataA 1 0) (dataB 1 0) = (-1 / 12 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 1 : ℕ) : ℝ) = 15 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_0_0, M5C_0_1, M5C_0_2, M5C_0_3, M5C_0_4, M5C_0_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 1 0 (-1 / τ) = zeta 12 * LerchSums.eta (2 * (-1 / τ)) / LerchSums.eta (-1 / τ) ^ 2 from rfl]
  rw [hf2, hS]
  rw [show multPref 1 2 τ = zeta 60 ^ (-1 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  rw [show multPref 1 3 τ = zeta 60 ^ (-7 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have key : zeta 12 * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -zeta 6 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -1 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -zeta 6 * vth5 1 (dataA 1 2) (dataB 1 2) τ + -1 * vth5 1 (dataA 1 2) (dataB 1 2) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 15 : ℝ) : ℂ) * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) * zeta 60 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * zeta 60 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ)) := by
    rw [sqrt15_c]
    simp only [sq2_120, sq5_120, sin1_120, sin2_120, sq3_120]
    rw [u_zpow 120 30 116 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 92 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 72 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 96 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 120 60 106 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 120 60 118 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 120 12 10 (0) (by push_cast; field_simp; ring), u_zeta 120 6 20 (0) (by push_cast; field_simp; ring), u_e 120 110 (-1 / 12 : ℝ) (-1) (by push_cast; ring)]
    rw [I_120]
    linear_combination (((1 : ℂ) * uN 120 ^ 165 + (-1 : ℂ) * uN 120 ^ 169 + (1 : ℂ) * uN 120 ^ 173 + (-2 : ℂ) * uN 120 ^ 177 + (2 : ℂ) * uN 120 ^ 181 + (-1 : ℂ) * uN 120 ^ 185 + (-1 : ℂ) * uN 120 ^ 189 + (1 : ℂ) * uN 120 ^ 193 + (-2 : ℂ) * uN 120 ^ 197 + (2 : ℂ) * uN 120 ^ 201 + (-2 : ℂ) * uN 120 ^ 205 + (-1 : ℂ) * uN 120 ^ 225 + (1 : ℂ) * uN 120 ^ 229 + (-1 : ℂ) * uN 120 ^ 233 + (2 : ℂ) * uN 120 ^ 237 + (-2 : ℂ) * uN 120 ^ 241 + (1 : ℂ) * uN 120 ^ 245 + (1 : ℂ) * uN 120 ^ 249 + (-1 : ℂ) * uN 120 ^ 253 + (1 : ℂ) * uN 120 ^ 255 + (2 : ℂ) * uN 120 ^ 257 + (-1 : ℂ) * uN 120 ^ 259 + (-3 : ℂ) * uN 120 ^ 261 + (1 : ℂ) * uN 120 ^ 263 + (3 : ℂ) * uN 120 ^ 265 + (-2 : ℂ) * uN 120 ^ 267 + (-1 : ℂ) * uN 120 ^ 269 + (2 : ℂ) * uN 120 ^ 271 + (-1 : ℂ) * uN 120 ^ 275 + (-1 : ℂ) * uN 120 ^ 279 + (-1 : ℂ) * uN 120 ^ 281 + (1 : ℂ) * uN 120 ^ 283 + (1 : ℂ) * uN 120 ^ 285 + (-2 : ℂ) * uN 120 ^ 287 + (-1 : ℂ) * uN 120 ^ 289 + (2 : ℂ) * uN 120 ^ 291 + (-2 : ℂ) * uN 120 ^ 295 + (-1 : ℂ) * uN 120 ^ 315 + (1 : ℂ) * uN 120 ^ 319 + (1 : ℂ) * uN 120 ^ 321 + (-1 : ℂ) * uN 120 ^ 323 + (-1 : ℂ) * uN 120 ^ 325 + (2 : ℂ) * uN 120 ^ 327 + (1 : ℂ) * uN 120 ^ 329 + (-2 : ℂ) * uN 120 ^ 331 + (1 : ℂ) * uN 120 ^ 335 + (1 : ℂ) * uN 120 ^ 339 + (1 : ℂ) * uN 120 ^ 341 + (-1 : ℂ) * uN 120 ^ 343 + (-1 : ℂ) * uN 120 ^ 345 + (2 : ℂ) * uN 120 ^ 347 + (1 : ℂ) * uN 120 ^ 349 + (-3 : ℂ) * uN 120 ^ 351 + (3 : ℂ) * uN 120 ^ 355 + (-1 : ℂ) * uN 120 ^ 359 + (2 : ℂ) * uN 120 ^ 369 + (-1 : ℂ) * uN 120 ^ 371 + (-2 : ℂ) * uN 120 ^ 373 + (1 : ℂ) * uN 120 ^ 375 + (2 : ℂ) * uN 120 ^ 377 + (-1 : ℂ) * uN 120 ^ 379 + (2 : ℂ) * uN 120 ^ 389 + (-2 : ℂ) * uN 120 ^ 393 + (2 : ℂ) * uN 120 ^ 397 + (1 : ℂ) * uN 120 ^ 411 + (-1 : ℂ) * uN 120 ^ 415 + (1 : ℂ) * uN 120 ^ 419 + (-2 : ℂ) * uN 120 ^ 429 + (1 : ℂ) * uN 120 ^ 431 + (2 : ℂ) * uN 120 ^ 433 + (-1 : ℂ) * uN 120 ^ 435 + (-2 : ℂ) * uN 120 ^ 437 + (1 : ℂ) * uN 120 ^ 439 + (-2 : ℂ) * uN 120 ^ 449 + (2 : ℂ) * uN 120 ^ 453 + (-2 : ℂ) * uN 120 ^ 457 + (2 : ℂ) * uN 120 ^ 459 + (-2 : ℂ) * uN 120 ^ 463 + (2 : ℂ) * uN 120 ^ 467 + (2 : ℂ) * uN 120 ^ 479 + (-2 : ℂ) * uN 120 ^ 483 + (2 : ℂ) * uN 120 ^ 487 + (-2 : ℂ) * uN 120 ^ 519 + (2 : ℂ) * uN 120 ^ 523 + (-2 : ℂ) * uN 120 ^ 527 + (-2 : ℂ) * uN 120 ^ 539 + (2 : ℂ) * uN 120 ^ 543 + (-2 : ℂ) * uN 120 ^ 547) * vth5 1 (dataA 1 2) (dataB 1 2) τ + ((1 : ℂ) * uN 120 ^ 165 + (-1 : ℂ) * uN 120 ^ 169 + (1 : ℂ) * uN 120 ^ 173 + (-2 : ℂ) * uN 120 ^ 177 + (2 : ℂ) * uN 120 ^ 181 + (-1 : ℂ) * uN 120 ^ 185 + (-1 : ℂ) * uN 120 ^ 189 + (1 : ℂ) * uN 120 ^ 193 + (-2 : ℂ) * uN 120 ^ 197 + (2 : ℂ) * uN 120 ^ 201 + (-2 : ℂ) * uN 120 ^ 205 + (-1 : ℂ) * uN 120 ^ 225 + (1 : ℂ) * uN 120 ^ 229 + (-1 : ℂ) * uN 120 ^ 233 + (1 : ℂ) * uN 120 ^ 237 + (-1 : ℂ) * uN 120 ^ 241 + (3 : ℂ) * uN 120 ^ 249 + (-3 : ℂ) * uN 120 ^ 253 + (1 : ℂ) * uN 120 ^ 255 + (3 : ℂ) * uN 120 ^ 257 + (-1 : ℂ) * uN 120 ^ 259 + (-1 : ℂ) * uN 120 ^ 261 + (1 : ℂ) * uN 120 ^ 263 + (1 : ℂ) * uN 120 ^ 265 + (-2 : ℂ) * uN 120 ^ 267 + (2 : ℂ) * uN 120 ^ 269 + (2 : ℂ) * uN 120 ^ 271 + (-4 : ℂ) * uN 120 ^ 273 + (-1 : ℂ) * uN 120 ^ 275 + (4 : ℂ) * uN 120 ^ 277 + (-1 : ℂ) * uN 120 ^ 279 + (-2 : ℂ) * uN 120 ^ 281 + (1 : ℂ) * uN 120 ^ 283 + (-2 : ℂ) * uN 120 ^ 287 + (2 : ℂ) * uN 120 ^ 291 + (-2 : ℂ) * uN 120 ^ 293 + (-2 : ℂ) * uN 120 ^ 295 + (3 : ℂ) * uN 120 ^ 297 + (-3 : ℂ) * uN 120 ^ 301 + (1 : ℂ) * uN 120 ^ 305 + (-2 : ℂ) * uN 120 ^ 309 + (2 : ℂ) * uN 120 ^ 313 + (-1 : ℂ) * uN 120 ^ 315 + (-1 : ℂ) * uN 120 ^ 317 + (1 : ℂ) * uN 120 ^ 319 + (-1 : ℂ) * uN 120 ^ 321 + (-1 : ℂ) * uN 120 ^ 323 + (1 : ℂ) * uN 120 ^ 325 + (1 : ℂ) * uN 120 ^ 327 + (-2 : ℂ) * uN 120 ^ 329 + (-1 : ℂ) * uN 120 ^ 331 + (4 : ℂ) * uN 120 ^ 333 + (-4 : ℂ) * uN 120 ^ 337 + (3 : ℂ) * uN 120 ^ 339 + (2 : ℂ) * uN 120 ^ 341 + (-3 : ℂ) * uN 120 ^ 343 + (2 : ℂ) * uN 120 ^ 345 + (3 : ℂ) * uN 120 ^ 347 + (-2 : ℂ) * uN 120 ^ 349 + (-1 : ℂ) * uN 120 ^ 351 + (4 : ℂ) * uN 120 ^ 353 + (1 : ℂ) * uN 120 ^ 355 + (-2 : ℂ) * uN 120 ^ 357 + (2 : ℂ) * uN 120 ^ 359 + (2 : ℂ) * uN 120 ^ 361 + (-4 : ℂ) * uN 120 ^ 363 + (2 : ℂ) * uN 120 ^ 365 + (4 : ℂ) * uN 120 ^ 367 + (-2 : ℂ) * uN 120 ^ 369 + (-2 : ℂ) * uN 120 ^ 371 + (2 : ℂ) * uN 120 ^ 373 + (-2 : ℂ) * uN 120 ^ 383 + (3 : ℂ) * uN 120 ^ 387 + (-3 : ℂ) * uN 120 ^ 391 + (1 : ℂ) * uN 120 ^ 395 + (-2 : ℂ) * uN 120 ^ 399 + (2 : ℂ) * uN 120 ^ 403 + (-2 : ℂ) * uN 120 ^ 405 + (-1 : ℂ) * uN 120 ^ 407 + (2 : ℂ) * uN 120 ^ 409 + (-1 : ℂ) * uN 120 ^ 411 + (-2 : ℂ) * uN 120 ^ 413 + (1 : ℂ) * uN 120 ^ 415 + (-2 : ℂ) * uN 120 ^ 419 + (4 : ℂ) * uN 120 ^ 423 + (-2 : ℂ) * uN 120 ^ 425 + (-4 : ℂ) * uN 120 ^ 427 + (2 : ℂ) * uN 120 ^ 429 + (2 : ℂ) * uN 120 ^ 431 + (-2 : ℂ) * uN 120 ^ 433 + (2 : ℂ) * uN 120 ^ 435 + (-2 : ℂ) * uN 120 ^ 439 + (4 : ℂ) * uN 120 ^ 443 + (-2 : ℂ) * uN 120 ^ 447 + (2 : ℂ) * uN 120 ^ 451 + (2 : ℂ) * uN 120 ^ 455 + (-2 : ℂ) * uN 120 ^ 459 + (2 : ℂ) * uN 120 ^ 463 + (-2 : ℂ) * uN 120 ^ 495 + (2 : ℂ) * uN 120 ^ 499 + (-2 : ℂ) * uN 120 ^ 503 + (-2 : ℂ) * uN 120 ^ 515 + (2 : ℂ) * uN 120 ^ 519 + (-2 : ℂ) * uN 120 ^ 523) * vth5 1 (dataA 1 3) (dataB 1 3) τ) * phi120
  calc _ = X * ((LerchSums.eta (τ / 2) * 1 * (zeta 12 * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -zeta 6 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -1 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -zeta 6 * vth5 1 (dataA 1 2) (dataB 1 2) τ + -1 * vth5 1 (dataA 1 2) (dataB 1 2) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 15 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((LerchSums.eta (τ / 2) * 1 * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) * zeta 60 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * zeta 60 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) hd) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) h5)]
        linear_combination (LerchSums.eta (τ / 2) * 1 * (2 * LerchSums.eta τ ^ 2)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_1_1 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (-1 / τ) 1 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ))) 1 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  have hF := (f_triple hτ).2
  have hf0 : LerchSums.eta (-1 / τ / 2) = sqrtBranch (-I * τ) * (((Real.sqrt 2 : ℝ) : ℂ) * LerchSums.eta (2 * τ)) := by
    have := congrFun hF 0; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]; ring
  have hf1 : LerchSums.eta ((-1 / τ + 1) / 2) = sqrtBranch (-I * τ) * LerchSums.eta ((τ + 1) / 2) := by
    have := congrFun hF 1; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]
  have hf2 : LerchSums.eta (2 * (-1 / τ)) = sqrtBranch (-I * τ) * (LerchSums.eta (τ / 2) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    have := congrFun hF 2; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul, inv_sqrt2_c]; ring
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 15 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 1 (-1 / τ) * vth5 1 (dataA 1 1) (dataB 1 1) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 1 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ))
  rw [vth5_S 1 _ _ hτ, sumrow_1_1 hτ, show B5 1 (dataA 1 1) (dataB 1 1) = (-1 / 12 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 1 : ℕ) : ℝ) = 15 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_1_0, M5C_1_1, M5C_1_2, M5C_1_3, M5C_1_4, M5C_1_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 1 1 (-1 / τ) = zeta 12 * LerchSums.eta (2 * (-1 / τ)) / LerchSums.eta (-1 / τ) ^ 2 from rfl]
  rw [hf2, hS]
  rw [show multPref 1 2 τ = zeta 60 ^ (-1 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  rw [show multPref 1 3 τ = zeta 60 ^ (-7 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have key : zeta 12 * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + zeta 5 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 2) (dataB 1 2) τ + -zeta 5 * vth5 1 (dataA 1 2) (dataB 1 2) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 15 : ℝ) : ℂ) * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * zeta 60 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + -(((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ)) * zeta 60 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ)) := by
    rw [sqrt15_c]
    simp only [sq2_120, sq5_120, sin1_120, sin2_120, sq3_120]
    rw [u_zpow 120 30 44 (11) (0) (by push_cast; field_simp; ring), u_zpow 120 30 68 (-13) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 92 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 48 (2) (0) (by push_cast; field_simp; ring), u_zpow 120 5 72 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 120 60 106 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 120 60 118 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 120 12 10 (0) (by push_cast; field_simp; ring), u_zeta 120 5 24 (0) (by push_cast; field_simp; ring), u_e 120 110 (-1 / 12 : ℝ) (-1) (by push_cast; ring)]
    rw [I_120]
    linear_combination (((1 : ℂ) * uN 120 ^ 189 + (-1 : ℂ) * uN 120 ^ 193 + (-1 : ℂ) * uN 120 ^ 201 + (1 : ℂ) * uN 120 ^ 205 + (2 : ℂ) * uN 120 ^ 209 + (-4 : ℂ) * uN 120 ^ 213 + (3 : ℂ) * uN 120 ^ 217 + (-3 : ℂ) * uN 120 ^ 221 + (3 : ℂ) * uN 120 ^ 225 + (-1 : ℂ) * uN 120 ^ 229 + (-3 : ℂ) * uN 120 ^ 233 + (2 : ℂ) * uN 120 ^ 237 + (-1 : ℂ) * uN 120 ^ 241 + (1 : ℂ) * uN 120 ^ 245 + (-1 : ℂ) * uN 120 ^ 249 + (-1 : ℂ) * uN 120 ^ 253 + (3 : ℂ) * uN 120 ^ 261 + (-3 : ℂ) * uN 120 ^ 265 + (3 : ℂ) * uN 120 ^ 269 + (-1 : ℂ) * uN 120 ^ 273 + (1 : ℂ) * uN 120 ^ 277 + (1 : ℂ) * uN 120 ^ 279 + (2 : ℂ) * uN 120 ^ 281 + (-1 : ℂ) * uN 120 ^ 283 + (-2 : ℂ) * uN 120 ^ 285 + (2 : ℂ) * uN 120 ^ 289 + (-1 : ℂ) * uN 120 ^ 291 + (1 : ℂ) * uN 120 ^ 295 + (-2 : ℂ) * uN 120 ^ 297 + (2 : ℂ) * uN 120 ^ 299 + (2 : ℂ) * uN 120 ^ 301 + (-4 : ℂ) * uN 120 ^ 303 + (3 : ℂ) * uN 120 ^ 307 + (-1 : ℂ) * uN 120 ^ 309 + (-3 : ℂ) * uN 120 ^ 311 + (1 : ℂ) * uN 120 ^ 313 + (3 : ℂ) * uN 120 ^ 315 + (-3 : ℂ) * uN 120 ^ 317 + (-1 : ℂ) * uN 120 ^ 319 + (2 : ℂ) * uN 120 ^ 321 + (-3 : ℂ) * uN 120 ^ 323 + (2 : ℂ) * uN 120 ^ 327 + (-3 : ℂ) * uN 120 ^ 329 + (-1 : ℂ) * uN 120 ^ 331 + (1 : ℂ) * uN 120 ^ 333 + (1 : ℂ) * uN 120 ^ 335 + (-1 : ℂ) * uN 120 ^ 337 + (-1 : ℂ) * uN 120 ^ 339 + (-1 : ℂ) * uN 120 ^ 343 + (2 : ℂ) * uN 120 ^ 345 + (-4 : ℂ) * uN 120 ^ 349 + (3 : ℂ) * uN 120 ^ 351 + (2 : ℂ) * uN 120 ^ 353 + (-3 : ℂ) * uN 120 ^ 355 + (2 : ℂ) * uN 120 ^ 357 + (3 : ℂ) * uN 120 ^ 359 + (-2 : ℂ) * uN 120 ^ 361 + (-1 : ℂ) * uN 120 ^ 363 + (4 : ℂ) * uN 120 ^ 365 + (1 : ℂ) * uN 120 ^ 367 + (-2 : ℂ) * uN 120 ^ 369 + (2 : ℂ) * uN 120 ^ 371 + (2 : ℂ) * uN 120 ^ 373 + (-2 : ℂ) * uN 120 ^ 375 + (2 : ℂ) * uN 120 ^ 377 + (2 : ℂ) * uN 120 ^ 379 + (-2 : ℂ) * uN 120 ^ 381 + (2 : ℂ) * uN 120 ^ 385 + (-2 : ℂ) * uN 120 ^ 387 + (2 : ℂ) * uN 120 ^ 391 + (-1 : ℂ) * uN 120 ^ 399 + (1 : ℂ) * uN 120 ^ 403 + (-3 : ℂ) * uN 120 ^ 407 + (2 : ℂ) * uN 120 ^ 411 + (-2 : ℂ) * uN 120 ^ 417 + (-3 : ℂ) * uN 120 ^ 419 + (2 : ℂ) * uN 120 ^ 421 + (1 : ℂ) * uN 120 ^ 423 + (-2 : ℂ) * uN 120 ^ 425 + (-1 : ℂ) * uN 120 ^ 427 + (2 : ℂ) * uN 120 ^ 435 + (-2 : ℂ) * uN 120 ^ 437 + (-4 : ℂ) * uN 120 ^ 439 + (2 : ℂ) * uN 120 ^ 441 + (2 : ℂ) * uN 120 ^ 443 + (-2 : ℂ) * uN 120 ^ 445 + (2 : ℂ) * uN 120 ^ 447 + (-2 : ℂ) * uN 120 ^ 451 + (4 : ℂ) * uN 120 ^ 455 + (-2 : ℂ) * uN 120 ^ 459 + (2 : ℂ) * uN 120 ^ 463 + (2 : ℂ) * uN 120 ^ 467 + (-2 : ℂ) * uN 120 ^ 471 + (2 : ℂ) * uN 120 ^ 475 + (-2 : ℂ) * uN 120 ^ 507 + (2 : ℂ) * uN 120 ^ 511 + (-2 : ℂ) * uN 120 ^ 515 + (-2 : ℂ) * uN 120 ^ 527 + (2 : ℂ) * uN 120 ^ 531 + (-2 : ℂ) * uN 120 ^ 535) * vth5 1 (dataA 1 2) (dataB 1 2) τ + ((1 : ℂ) * uN 120 ^ 173 + (-1 : ℂ) * uN 120 ^ 177 + (1 : ℂ) * uN 120 ^ 181 + (-2 : ℂ) * uN 120 ^ 185 + (1 : ℂ) * uN 120 ^ 189 + (-2 : ℂ) * uN 120 ^ 197 + (3 : ℂ) * uN 120 ^ 201 + (-4 : ℂ) * uN 120 ^ 205 + (2 : ℂ) * uN 120 ^ 209 + (1 : ℂ) * uN 120 ^ 213 + (-3 : ℂ) * uN 120 ^ 217 + (5 : ℂ) * uN 120 ^ 221 + (-6 : ℂ) * uN 120 ^ 225 + (5 : ℂ) * uN 120 ^ 229 + (-2 : ℂ) * uN 120 ^ 237 + (3 : ℂ) * uN 120 ^ 241 + (-4 : ℂ) * uN 120 ^ 245 + (5 : ℂ) * uN 120 ^ 249 + (-3 : ℂ) * uN 120 ^ 253 + (1 : ℂ) * uN 120 ^ 257 + (-2 : ℂ) * uN 120 ^ 261 + (1 : ℂ) * uN 120 ^ 263 + (2 : ℂ) * uN 120 ^ 265 + (-1 : ℂ) * uN 120 ^ 267 + (-1 : ℂ) * uN 120 ^ 269 + (1 : ℂ) * uN 120 ^ 271 + (-1 : ℂ) * uN 120 ^ 273 + (-2 : ℂ) * uN 120 ^ 275 + (1 : ℂ) * uN 120 ^ 277 + (1 : ℂ) * uN 120 ^ 279 + (-4 : ℂ) * uN 120 ^ 281 + (4 : ℂ) * uN 120 ^ 285 + (-2 : ℂ) * uN 120 ^ 287 + (-4 : ℂ) * uN 120 ^ 289 + (3 : ℂ) * uN 120 ^ 291 + (-4 : ℂ) * uN 120 ^ 295 + (2 : ℂ) * uN 120 ^ 297 + (2 : ℂ) * uN 120 ^ 299 + (-4 : ℂ) * uN 120 ^ 301 + (1 : ℂ) * uN 120 ^ 303 + (4 : ℂ) * uN 120 ^ 305 + (-3 : ℂ) * uN 120 ^ 307 + (-3 : ℂ) * uN 120 ^ 309 + (5 : ℂ) * uN 120 ^ 311 + (1 : ℂ) * uN 120 ^ 313 + (-6 : ℂ) * uN 120 ^ 315 + (3 : ℂ) * uN 120 ^ 317 + (5 : ℂ) * uN 120 ^ 319 + (-4 : ℂ) * uN 120 ^ 321 + (4 : ℂ) * uN 120 ^ 325 + (-2 : ℂ) * uN 120 ^ 327 + (-1 : ℂ) * uN 120 ^ 329 + (3 : ℂ) * uN 120 ^ 331 + (1 : ℂ) * uN 120 ^ 333 + (-4 : ℂ) * uN 120 ^ 335 + (1 : ℂ) * uN 120 ^ 337 + (5 : ℂ) * uN 120 ^ 339 + (-2 : ℂ) * uN 120 ^ 341 + (-3 : ℂ) * uN 120 ^ 343 + (2 : ℂ) * uN 120 ^ 345 + (1 : ℂ) * uN 120 ^ 347 + (-2 : ℂ) * uN 120 ^ 351 + (2 : ℂ) * uN 120 ^ 355 + (-2 : ℂ) * uN 120 ^ 357 + (-1 : ℂ) * uN 120 ^ 359 + (2 : ℂ) * uN 120 ^ 361 + (-1 : ℂ) * uN 120 ^ 363 + (-2 : ℂ) * uN 120 ^ 365 + (1 : ℂ) * uN 120 ^ 367 + (-4 : ℂ) * uN 120 ^ 371 + (4 : ℂ) * uN 120 ^ 375 + (-2 : ℂ) * uN 120 ^ 377 + (-4 : ℂ) * uN 120 ^ 379 + (2 : ℂ) * uN 120 ^ 381 + (-2 : ℂ) * uN 120 ^ 385 + (2 : ℂ) * uN 120 ^ 387 + (-4 : ℂ) * uN 120 ^ 391 + (4 : ℂ) * uN 120 ^ 395 + (-3 : ℂ) * uN 120 ^ 399 + (1 : ℂ) * uN 120 ^ 403 + (3 : ℂ) * uN 120 ^ 407 + (-4 : ℂ) * uN 120 ^ 411 + (4 : ℂ) * uN 120 ^ 415 + (2 : ℂ) * uN 120 ^ 417 + (-1 : ℂ) * uN 120 ^ 419 + (-2 : ℂ) * uN 120 ^ 421 + (1 : ℂ) * uN 120 ^ 423 + (2 : ℂ) * uN 120 ^ 425 + (1 : ℂ) * uN 120 ^ 427 + (-2 : ℂ) * uN 120 ^ 431 + (2 : ℂ) * uN 120 ^ 435 + (2 : ℂ) * uN 120 ^ 437 + (-2 : ℂ) * uN 120 ^ 441 + (2 : ℂ) * uN 120 ^ 445 + (-2 : ℂ) * uN 120 ^ 447 + (2 : ℂ) * uN 120 ^ 451 + (-2 : ℂ) * uN 120 ^ 455 + (-2 : ℂ) * uN 120 ^ 467 + (2 : ℂ) * uN 120 ^ 471 + (-2 : ℂ) * uN 120 ^ 475 + (2 : ℂ) * uN 120 ^ 507 + (-2 : ℂ) * uN 120 ^ 511 + (2 : ℂ) * uN 120 ^ 515 + (2 : ℂ) * uN 120 ^ 527 + (-2 : ℂ) * uN 120 ^ 531 + (2 : ℂ) * uN 120 ^ 535) * vth5 1 (dataA 1 3) (dataB 1 3) τ) * phi120
  calc _ = X * ((LerchSums.eta (τ / 2) * 1 * (zeta 12 * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ + zeta 5 * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 2) (dataB 1 2) τ + -zeta 5 * vth5 1 (dataA 1 2) (dataB 1 2) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 15 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((LerchSums.eta (τ / 2) * 1 * (2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * zeta 60 ^ (-1 : ℤ) * vth5 1 (dataA 1 2) (dataB 1 2) τ + -(((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ)) * zeta 60 ^ (-7 : ℤ) * vth5 1 (dataA 1 3) (dataB 1 3) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) hd) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) h5)]
        linear_combination (LerchSums.eta (τ / 2) * 1 * (2 * LerchSums.eta τ ^ 2)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_1_2 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (-1 / τ) 2 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ))) 2 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  have hF := (f_triple hτ).2
  have hf0 : LerchSums.eta (-1 / τ / 2) = sqrtBranch (-I * τ) * (((Real.sqrt 2 : ℝ) : ℂ) * LerchSums.eta (2 * τ)) := by
    have := congrFun hF 0; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]; ring
  have hf1 : LerchSums.eta ((-1 / τ + 1) / 2) = sqrtBranch (-I * τ) * LerchSums.eta ((τ + 1) / 2) := by
    have := congrFun hF 1; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]
  have hf2 : LerchSums.eta (2 * (-1 / τ)) = sqrtBranch (-I * τ) * (LerchSums.eta (τ / 2) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    have := congrFun hF 2; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul, inv_sqrt2_c]; ring
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 15 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 2 (-1 / τ) * vth5 1 (dataA 1 2) (dataB 1 2) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 2 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ))
  rw [vth5_S 1 _ _ hτ, sumrow_1_2 hτ, show B5 1 (dataA 1 2) (dataB 1 2) = (1 / 60 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 1 : ℕ) : ℝ) = 15 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_2_0, M5C_2_1, M5C_2_2, M5C_2_3, M5C_2_4, M5C_2_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 1 2 (-1 / τ) = zeta 60 ^ (-1 : ℤ) * LerchSums.eta ((-1 / τ) / 2) / (2 * LerchSums.eta (-1 / τ) ^ 2) from rfl]
  rw [hf0, hS]
  rw [show multPref 1 0 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
  rw [show multPref 1 1 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
  have key : zeta 60 ^ (-1 : ℤ) * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((1 / 60 : ℝ)) : ℂ)) * (zeta 15 * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 10 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 15 ^ (-2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + zeta 10 ^ (-3 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 15 ^ (7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 15 ^ (4 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ + -zeta 10 * vth5 1 (dataA 1 0) (dataB 1 0) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 15 : ℝ) : ℂ) * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 2 * zeta 12 * vth5 1 (dataA 1 0) (dataB 1 0) τ + ((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 2 * zeta 12 * vth5 1 (dataA 1 1) (dataB 1 1) τ)) := by
    rw [sqrt15_c]
    simp only [sq2_120, sq5_120, sin1_120, sin2_120, sq3_120]
    rw [u_zpow 120 10 108 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 120 10 36 (3) (0) (by push_cast; field_simp; ring), u_zpow 120 10 84 (-3) (-1) (by push_cast; field_simp; ring), u_zpow 120 15 104 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 120 15 32 (4) (0) (by push_cast; field_simp; ring), u_zpow 120 15 56 (7) (0) (by push_cast; field_simp; ring), u_zpow 120 60 118 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 120 10 12 (0) (by push_cast; field_simp; ring), u_zeta 120 12 10 (0) (by push_cast; field_simp; ring), u_zeta 120 15 8 (0) (by push_cast; field_simp; ring), u_e 120 2 (1 / 60 : ℝ) (0) (by push_cast; ring)]
    rw [I_120]
    linear_combination (((-1 : ℂ) * uN 120 ^ 77 + (1 : ℂ) * uN 120 ^ 81 + (-1 : ℂ) * uN 120 ^ 85 + (2 : ℂ) * uN 120 ^ 89 + (-2 : ℂ) * uN 120 ^ 93 + (1 : ℂ) * uN 120 ^ 97 + (1 : ℂ) * uN 120 ^ 101 + (-1 : ℂ) * uN 120 ^ 105 + (2 : ℂ) * uN 120 ^ 109 + (-2 : ℂ) * uN 120 ^ 113 + (2 : ℂ) * uN 120 ^ 117 + (1 : ℂ) * uN 120 ^ 137 + (-1 : ℂ) * uN 120 ^ 141 + (1 : ℂ) * uN 120 ^ 145 + (-2 : ℂ) * uN 120 ^ 149 + (2 : ℂ) * uN 120 ^ 153 + (-1 : ℂ) * uN 120 ^ 157 + (-1 : ℂ) * uN 120 ^ 161 + (1 : ℂ) * uN 120 ^ 165 + (-1 : ℂ) * uN 120 ^ 167 + (-2 : ℂ) * uN 120 ^ 169 + (1 : ℂ) * uN 120 ^ 171 + (2 : ℂ) * uN 120 ^ 173 + (-1 : ℂ) * uN 120 ^ 175 + (-2 : ℂ) * uN 120 ^ 177 + (2 : ℂ) * uN 120 ^ 179 + (-2 : ℂ) * uN 120 ^ 183 + (2 : ℂ) * uN 120 ^ 185 + (1 : ℂ) * uN 120 ^ 187 + (-2 : ℂ) * uN 120 ^ 189 + (1 : ℂ) * uN 120 ^ 191 + (2 : ℂ) * uN 120 ^ 193 + (-1 : ℂ) * uN 120 ^ 195 + (2 : ℂ) * uN 120 ^ 199 + (-2 : ℂ) * uN 120 ^ 203 + (2 : ℂ) * uN 120 ^ 205 + (2 : ℂ) * uN 120 ^ 207 + (-2 : ℂ) * uN 120 ^ 209 + (2 : ℂ) * uN 120 ^ 213 + (1 : ℂ) * uN 120 ^ 227 + (-1 : ℂ) * uN 120 ^ 231 + (1 : ℂ) * uN 120 ^ 235 + (-2 : ℂ) * uN 120 ^ 239 + (2 : ℂ) * uN 120 ^ 243 + (-2 : ℂ) * uN 120 ^ 245 + (-1 : ℂ) * uN 120 ^ 247 + (2 : ℂ) * uN 120 ^ 249 + (-1 : ℂ) * uN 120 ^ 251 + (-2 : ℂ) * uN 120 ^ 253 + (1 : ℂ) * uN 120 ^ 255 + (-2 : ℂ) * uN 120 ^ 259 + (2 : ℂ) * uN 120 ^ 263 + (-2 : ℂ) * uN 120 ^ 265 + (-2 : ℂ) * uN 120 ^ 267 + (2 : ℂ) * uN 120 ^ 269 + (-2 : ℂ) * uN 120 ^ 273 + (2 : ℂ) * uN 120 ^ 275 + (-2 : ℂ) * uN 120 ^ 279 + (2 : ℂ) * uN 120 ^ 283 + (2 : ℂ) * uN 120 ^ 295 + (-2 : ℂ) * uN 120 ^ 299 + (2 : ℂ) * uN 120 ^ 303 + (-2 : ℂ) * uN 120 ^ 335 + (2 : ℂ) * uN 120 ^ 339 + (-2 : ℂ) * uN 120 ^ 343 + (-2 : ℂ) * uN 120 ^ 355 + (2 : ℂ) * uN 120 ^ 359 + (-2 : ℂ) * uN 120 ^ 363) * vth5 1 (dataA 1 0) (dataB 1 0) τ + ((-1 : ℂ) * uN 120 ^ 89 + (1 : ℂ) * uN 120 ^ 93 + (-1 : ℂ) * uN 120 ^ 97 + (2 : ℂ) * uN 120 ^ 101 + (-2 : ℂ) * uN 120 ^ 105 + (1 : ℂ) * uN 120 ^ 109 + (1 : ℂ) * uN 120 ^ 113 + (-1 : ℂ) * uN 120 ^ 117 + (2 : ℂ) * uN 120 ^ 121 + (-2 : ℂ) * uN 120 ^ 125 + (2 : ℂ) * uN 120 ^ 129 + (1 : ℂ) * uN 120 ^ 149 + (-1 : ℂ) * uN 120 ^ 153 + (1 : ℂ) * uN 120 ^ 157 + (-1 : ℂ) * uN 120 ^ 161 + (1 : ℂ) * uN 120 ^ 165 + (-3 : ℂ) * uN 120 ^ 173 + (3 : ℂ) * uN 120 ^ 177 + (-1 : ℂ) * uN 120 ^ 179 + (-3 : ℂ) * uN 120 ^ 181 + (1 : ℂ) * uN 120 ^ 183 + (1 : ℂ) * uN 120 ^ 185 + (-1 : ℂ) * uN 120 ^ 187 + (-2 : ℂ) * uN 120 ^ 189 + (2 : ℂ) * uN 120 ^ 191 + (-1 : ℂ) * uN 120 ^ 193 + (-2 : ℂ) * uN 120 ^ 195 + (3 : ℂ) * uN 120 ^ 197 + (1 : ℂ) * uN 120 ^ 199 + (-1 : ℂ) * uN 120 ^ 201 + (1 : ℂ) * uN 120 ^ 203 + (-1 : ℂ) * uN 120 ^ 205 + (-1 : ℂ) * uN 120 ^ 207 + (1 : ℂ) * uN 120 ^ 209 + (2 : ℂ) * uN 120 ^ 211 + (-2 : ℂ) * uN 120 ^ 215 + (2 : ℂ) * uN 120 ^ 217 + (2 : ℂ) * uN 120 ^ 219 + (1 : ℂ) * uN 120 ^ 221 + (-3 : ℂ) * uN 120 ^ 225 + (4 : ℂ) * uN 120 ^ 229 + (-1 : ℂ) * uN 120 ^ 233 + (1 : ℂ) * uN 120 ^ 237 + (1 : ℂ) * uN 120 ^ 239 + (-1 : ℂ) * uN 120 ^ 243 + (-2 : ℂ) * uN 120 ^ 245 + (1 : ℂ) * uN 120 ^ 247 + (2 : ℂ) * uN 120 ^ 249 + (-1 : ℂ) * uN 120 ^ 251 + (1 : ℂ) * uN 120 ^ 255 + (-2 : ℂ) * uN 120 ^ 257 + (2 : ℂ) * uN 120 ^ 261 + (-3 : ℂ) * uN 120 ^ 263 + (-2 : ℂ) * uN 120 ^ 265 + (3 : ℂ) * uN 120 ^ 267 + (-2 : ℂ) * uN 120 ^ 269 + (-3 : ℂ) * uN 120 ^ 271 + (2 : ℂ) * uN 120 ^ 273 + (1 : ℂ) * uN 120 ^ 275 + (-4 : ℂ) * uN 120 ^ 277 + (-2 : ℂ) * uN 120 ^ 279 + (2 : ℂ) * uN 120 ^ 281 + (-1 : ℂ) * uN 120 ^ 283 + (-2 : ℂ) * uN 120 ^ 285 + (3 : ℂ) * uN 120 ^ 287 + (-2 : ℂ) * uN 120 ^ 289 + (-1 : ℂ) * uN 120 ^ 291 + (2 : ℂ) * uN 120 ^ 293 + (-1 : ℂ) * uN 120 ^ 295 + (1 : ℂ) * uN 120 ^ 299 + (-2 : ℂ) * uN 120 ^ 301 + (2 : ℂ) * uN 120 ^ 305 + (2 : ℂ) * uN 120 ^ 307 + (-2 : ℂ) * uN 120 ^ 309 + (1 : ℂ) * uN 120 ^ 311 + (2 : ℂ) * uN 120 ^ 313 + (-3 : ℂ) * uN 120 ^ 315 + (2 : ℂ) * uN 120 ^ 317 + (4 : ℂ) * uN 120 ^ 319 + (-4 : ℂ) * uN 120 ^ 321 + (-1 : ℂ) * uN 120 ^ 323 + (4 : ℂ) * uN 120 ^ 325 + (1 : ℂ) * uN 120 ^ 327 + (-2 : ℂ) * uN 120 ^ 329 + (2 : ℂ) * uN 120 ^ 333 + (-2 : ℂ) * uN 120 ^ 335 + (2 : ℂ) * uN 120 ^ 339 + (-2 : ℂ) * uN 120 ^ 341 + (2 : ℂ) * uN 120 ^ 345 + (-2 : ℂ) * uN 120 ^ 347 + (2 : ℂ) * uN 120 ^ 351 + (-2 : ℂ) * uN 120 ^ 355 + (-2 : ℂ) * uN 120 ^ 359 + (2 : ℂ) * uN 120 ^ 363 + (-4 : ℂ) * uN 120 ^ 367 + (2 : ℂ) * uN 120 ^ 371 + (-2 : ℂ) * uN 120 ^ 375 + (-2 : ℂ) * uN 120 ^ 379 + (2 : ℂ) * uN 120 ^ 383 + (-2 : ℂ) * uN 120 ^ 391 + (2 : ℂ) * uN 120 ^ 395 + (-2 : ℂ) * uN 120 ^ 399 + (2 : ℂ) * uN 120 ^ 403 + (2 : ℂ) * uN 120 ^ 407 + (-4 : ℂ) * uN 120 ^ 411 + (4 : ℂ) * uN 120 ^ 415 + (-2 : ℂ) * uN 120 ^ 419 + (2 : ℂ) * uN 120 ^ 423 + (-2 : ℂ) * uN 120 ^ 431 + (2 : ℂ) * uN 120 ^ 435) * vth5 1 (dataA 1 1) (dataB 1 1) τ) * phi120
  calc _ = X * ((LerchSums.eta (2 * τ) * 1 * (zeta 60 ^ (-1 : ℤ) * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((1 / 60 : ℝ)) : ℂ)) * (zeta 15 * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 10 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 15 ^ (-2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + zeta 10 ^ (-3 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 15 ^ (7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 10 ^ (3 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 15 ^ (4 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ + -zeta 10 * vth5 1 (dataA 1 0) (dataB 1 0) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 15 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((LerchSums.eta (2 * τ) * 1 * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 2 * zeta 12 * vth5 1 (dataA 1 0) (dataB 1 0) τ + ((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 2 * zeta 12 * vth5 1 (dataA 1 1) (dataB 1 1) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) hd) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) h5)]
        linear_combination (LerchSums.eta (2 * τ) * 1 * (2 * LerchSums.eta τ ^ 2)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_1_3 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (-1 / τ) 3 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ))) 3 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  have hF := (f_triple hτ).2
  have hf0 : LerchSums.eta (-1 / τ / 2) = sqrtBranch (-I * τ) * (((Real.sqrt 2 : ℝ) : ℂ) * LerchSums.eta (2 * τ)) := by
    have := congrFun hF 0; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]; ring
  have hf1 : LerchSums.eta ((-1 / τ + 1) / 2) = sqrtBranch (-I * τ) * LerchSums.eta ((τ + 1) / 2) := by
    have := congrFun hF 1; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]
  have hf2 : LerchSums.eta (2 * (-1 / τ)) = sqrtBranch (-I * τ) * (LerchSums.eta (τ / 2) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    have := congrFun hF 2; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul, inv_sqrt2_c]; ring
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 15 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 3 (-1 / τ) * vth5 1 (dataA 1 3) (dataB 1 3) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 3 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ))
  rw [vth5_S 1 _ _ hτ, sumrow_1_3 hτ, show B5 1 (dataA 1 3) (dataB 1 3) = (7 / 60 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 1 : ℕ) : ℝ) = 15 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_3_0, M5C_3_1, M5C_3_2, M5C_3_3, M5C_3_4, M5C_3_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 1 3 (-1 / τ) = zeta 60 ^ (-7 : ℤ) * LerchSums.eta ((-1 / τ) / 2) / (2 * LerchSums.eta (-1 / τ) ^ 2) from rfl]
  rw [hf0, hS]
  rw [show multPref 1 0 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
  rw [show multPref 1 1 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
  have key : zeta 60 ^ (-7 : ℤ) * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((7 / 60 : ℝ)) : ℂ)) * (zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 30 ^ (-13 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + zeta 5 ^ (2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 30 ^ (-7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ + -zeta 5 * vth5 1 (dataA 1 0) (dataB 1 0) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 15 : ℝ) : ℂ) * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 2 * zeta 12 * vth5 1 (dataA 1 0) (dataB 1 0) τ + -(((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) * 2 * zeta 12 * vth5 1 (dataA 1 1) (dataB 1 1) τ)) := by
    rw [sqrt15_c]
    simp only [sq2_120, sq5_120, sin1_120, sin2_120, sq3_120]
    rw [u_zpow 120 30 116 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 44 (11) (0) (by push_cast; field_simp; ring), u_zpow 120 30 68 (-13) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 92 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 48 (2) (0) (by push_cast; field_simp; ring), u_zpow 120 5 72 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 96 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 120 60 106 (-7) (-1) (by push_cast; field_simp; ring), u_zeta 120 12 10 (0) (by push_cast; field_simp; ring), u_zeta 120 5 24 (0) (by push_cast; field_simp; ring), u_e 120 14 (7 / 60 : ℝ) (0) (by push_cast; ring)]
    rw [I_120]
    linear_combination (((-1 : ℂ) * uN 120 ^ 89 + (1 : ℂ) * uN 120 ^ 93 + (-1 : ℂ) * uN 120 ^ 97 + (2 : ℂ) * uN 120 ^ 101 + (-2 : ℂ) * uN 120 ^ 105 + (1 : ℂ) * uN 120 ^ 109 + (1 : ℂ) * uN 120 ^ 113 + (-1 : ℂ) * uN 120 ^ 117 + (2 : ℂ) * uN 120 ^ 121 + (-2 : ℂ) * uN 120 ^ 125 + (2 : ℂ) * uN 120 ^ 129 + (1 : ℂ) * uN 120 ^ 149 + (-1 : ℂ) * uN 120 ^ 153 + (1 : ℂ) * uN 120 ^ 157 + (-1 : ℂ) * uN 120 ^ 161 + (1 : ℂ) * uN 120 ^ 165 + (-3 : ℂ) * uN 120 ^ 173 + (3 : ℂ) * uN 120 ^ 177 + (-1 : ℂ) * uN 120 ^ 179 + (-3 : ℂ) * uN 120 ^ 181 + (1 : ℂ) * uN 120 ^ 183 + (1 : ℂ) * uN 120 ^ 185 + (-1 : ℂ) * uN 120 ^ 187 + (-1 : ℂ) * uN 120 ^ 189 + (2 : ℂ) * uN 120 ^ 191 + (-2 : ℂ) * uN 120 ^ 193 + (-2 : ℂ) * uN 120 ^ 195 + (4 : ℂ) * uN 120 ^ 197 + (1 : ℂ) * uN 120 ^ 199 + (-4 : ℂ) * uN 120 ^ 201 + (1 : ℂ) * uN 120 ^ 203 + (2 : ℂ) * uN 120 ^ 205 + (-1 : ℂ) * uN 120 ^ 207 + (2 : ℂ) * uN 120 ^ 211 + (-2 : ℂ) * uN 120 ^ 215 + (2 : ℂ) * uN 120 ^ 217 + (2 : ℂ) * uN 120 ^ 219 + (-3 : ℂ) * uN 120 ^ 221 + (3 : ℂ) * uN 120 ^ 225 + (-1 : ℂ) * uN 120 ^ 229 + (2 : ℂ) * uN 120 ^ 233 + (-2 : ℂ) * uN 120 ^ 237 + (1 : ℂ) * uN 120 ^ 239 + (1 : ℂ) * uN 120 ^ 241 + (-1 : ℂ) * uN 120 ^ 243 + (1 : ℂ) * uN 120 ^ 245 + (1 : ℂ) * uN 120 ^ 247 + (-1 : ℂ) * uN 120 ^ 249 + (-1 : ℂ) * uN 120 ^ 251 + (2 : ℂ) * uN 120 ^ 253 + (1 : ℂ) * uN 120 ^ 255 + (-4 : ℂ) * uN 120 ^ 257 + (4 : ℂ) * uN 120 ^ 261 + (-3 : ℂ) * uN 120 ^ 263 + (-2 : ℂ) * uN 120 ^ 265 + (3 : ℂ) * uN 120 ^ 267 + (-2 : ℂ) * uN 120 ^ 269 + (-3 : ℂ) * uN 120 ^ 271 + (2 : ℂ) * uN 120 ^ 273 + (1 : ℂ) * uN 120 ^ 275 + (-4 : ℂ) * uN 120 ^ 277 + (-1 : ℂ) * uN 120 ^ 279 + (2 : ℂ) * uN 120 ^ 281 + (-2 : ℂ) * uN 120 ^ 283 + (-2 : ℂ) * uN 120 ^ 285 + (4 : ℂ) * uN 120 ^ 287 + (-2 : ℂ) * uN 120 ^ 289 + (-4 : ℂ) * uN 120 ^ 291 + (2 : ℂ) * uN 120 ^ 293 + (2 : ℂ) * uN 120 ^ 295 + (-2 : ℂ) * uN 120 ^ 297 + (2 : ℂ) * uN 120 ^ 307 + (-3 : ℂ) * uN 120 ^ 311 + (3 : ℂ) * uN 120 ^ 315 + (-1 : ℂ) * uN 120 ^ 319 + (2 : ℂ) * uN 120 ^ 323 + (-2 : ℂ) * uN 120 ^ 327 + (2 : ℂ) * uN 120 ^ 329 + (1 : ℂ) * uN 120 ^ 331 + (-2 : ℂ) * uN 120 ^ 333 + (1 : ℂ) * uN 120 ^ 335 + (2 : ℂ) * uN 120 ^ 337 + (-1 : ℂ) * uN 120 ^ 339 + (2 : ℂ) * uN 120 ^ 343 + (-4 : ℂ) * uN 120 ^ 347 + (2 : ℂ) * uN 120 ^ 349 + (4 : ℂ) * uN 120 ^ 351 + (-2 : ℂ) * uN 120 ^ 353 + (-2 : ℂ) * uN 120 ^ 355 + (2 : ℂ) * uN 120 ^ 357 + (-2 : ℂ) * uN 120 ^ 359 + (2 : ℂ) * uN 120 ^ 363 + (-4 : ℂ) * uN 120 ^ 367 + (2 : ℂ) * uN 120 ^ 371 + (-2 : ℂ) * uN 120 ^ 375 + (-2 : ℂ) * uN 120 ^ 379 + (2 : ℂ) * uN 120 ^ 383 + (-2 : ℂ) * uN 120 ^ 387 + (2 : ℂ) * uN 120 ^ 419 + (-2 : ℂ) * uN 120 ^ 423 + (2 : ℂ) * uN 120 ^ 427 + (2 : ℂ) * uN 120 ^ 439 + (-2 : ℂ) * uN 120 ^ 443 + (2 : ℂ) * uN 120 ^ 447) * vth5 1 (dataA 1 0) (dataB 1 0) τ + ((1 : ℂ) * uN 120 ^ 77 + (-1 : ℂ) * uN 120 ^ 81 + (1 : ℂ) * uN 120 ^ 85 + (-2 : ℂ) * uN 120 ^ 89 + (2 : ℂ) * uN 120 ^ 93 + (-1 : ℂ) * uN 120 ^ 97 + (-1 : ℂ) * uN 120 ^ 101 + (1 : ℂ) * uN 120 ^ 105 + (-2 : ℂ) * uN 120 ^ 109 + (2 : ℂ) * uN 120 ^ 113 + (-2 : ℂ) * uN 120 ^ 117 + (-1 : ℂ) * uN 120 ^ 137 + (1 : ℂ) * uN 120 ^ 141 + (-1 : ℂ) * uN 120 ^ 145 + (2 : ℂ) * uN 120 ^ 149 + (-2 : ℂ) * uN 120 ^ 153 + (1 : ℂ) * uN 120 ^ 157 + (1 : ℂ) * uN 120 ^ 161 + (-1 : ℂ) * uN 120 ^ 165 + (1 : ℂ) * uN 120 ^ 167 + (2 : ℂ) * uN 120 ^ 169 + (-1 : ℂ) * uN 120 ^ 171 + (-3 : ℂ) * uN 120 ^ 173 + (1 : ℂ) * uN 120 ^ 175 + (4 : ℂ) * uN 120 ^ 177 + (-2 : ℂ) * uN 120 ^ 179 + (-2 : ℂ) * uN 120 ^ 181 + (2 : ℂ) * uN 120 ^ 183 + (1 : ℂ) * uN 120 ^ 185 + (-1 : ℂ) * uN 120 ^ 187 + (-2 : ℂ) * uN 120 ^ 189 + (-1 : ℂ) * uN 120 ^ 191 + (1 : ℂ) * uN 120 ^ 193 + (1 : ℂ) * uN 120 ^ 195 + (1 : ℂ) * uN 120 ^ 197 + (-2 : ℂ) * uN 120 ^ 199 + (-3 : ℂ) * uN 120 ^ 201 + (2 : ℂ) * uN 120 ^ 203 + (2 : ℂ) * uN 120 ^ 205 + (-2 : ℂ) * uN 120 ^ 207 + (-4 : ℂ) * uN 120 ^ 209 + (3 : ℂ) * uN 120 ^ 213 + (-2 : ℂ) * uN 120 ^ 217 + (-2 : ℂ) * uN 120 ^ 221 + (3 : ℂ) * uN 120 ^ 225 + (-1 : ℂ) * uN 120 ^ 227 + (-4 : ℂ) * uN 120 ^ 229 + (1 : ℂ) * uN 120 ^ 231 + (3 : ℂ) * uN 120 ^ 233 + (-1 : ℂ) * uN 120 ^ 235 + (-1 : ℂ) * uN 120 ^ 237 + (2 : ℂ) * uN 120 ^ 239 + (-1 : ℂ) * uN 120 ^ 241 + (-2 : ℂ) * uN 120 ^ 243 + (4 : ℂ) * uN 120 ^ 245 + (1 : ℂ) * uN 120 ^ 247 + (-4 : ℂ) * uN 120 ^ 249 + (1 : ℂ) * uN 120 ^ 251 + (4 : ℂ) * uN 120 ^ 253 + (-1 : ℂ) * uN 120 ^ 255 + (2 : ℂ) * uN 120 ^ 259 + (-3 : ℂ) * uN 120 ^ 263 + (2 : ℂ) * uN 120 ^ 265 + (4 : ℂ) * uN 120 ^ 267 + (-2 : ℂ) * uN 120 ^ 269 + (-2 : ℂ) * uN 120 ^ 271 + (2 : ℂ) * uN 120 ^ 273 + (1 : ℂ) * uN 120 ^ 275 + (-2 : ℂ) * uN 120 ^ 279 + (2 : ℂ) * uN 120 ^ 281 + (1 : ℂ) * uN 120 ^ 283 + (-4 : ℂ) * uN 120 ^ 285 + (1 : ℂ) * uN 120 ^ 287 + (4 : ℂ) * uN 120 ^ 289 + (-3 : ℂ) * uN 120 ^ 291 + (-2 : ℂ) * uN 120 ^ 293 + (2 : ℂ) * uN 120 ^ 295 + (-4 : ℂ) * uN 120 ^ 299 + (2 : ℂ) * uN 120 ^ 301 + (3 : ℂ) * uN 120 ^ 303 + (-6 : ℂ) * uN 120 ^ 305 + (-2 : ℂ) * uN 120 ^ 307 + (6 : ℂ) * uN 120 ^ 309 + (-2 : ℂ) * uN 120 ^ 311 + (-4 : ℂ) * uN 120 ^ 313 + (3 : ℂ) * uN 120 ^ 315 + (-4 : ℂ) * uN 120 ^ 319 + (2 : ℂ) * uN 120 ^ 321 + (3 : ℂ) * uN 120 ^ 323 + (-4 : ℂ) * uN 120 ^ 325 + (-1 : ℂ) * uN 120 ^ 327 + (4 : ℂ) * uN 120 ^ 329 + (-1 : ℂ) * uN 120 ^ 331 + (-2 : ℂ) * uN 120 ^ 333 + (4 : ℂ) * uN 120 ^ 335 + (-4 : ℂ) * uN 120 ^ 339 + (2 : ℂ) * uN 120 ^ 341 + (4 : ℂ) * uN 120 ^ 343 + (-2 : ℂ) * uN 120 ^ 345 + (2 : ℂ) * uN 120 ^ 349 + (2 : ℂ) * uN 120 ^ 355 + (-2 : ℂ) * uN 120 ^ 359 + (2 : ℂ) * uN 120 ^ 363 + (2 : ℂ) * uN 120 ^ 371 + (-4 : ℂ) * uN 120 ^ 375 + (4 : ℂ) * uN 120 ^ 379 + (-2 : ℂ) * uN 120 ^ 383 + (2 : ℂ) * uN 120 ^ 391 + (-6 : ℂ) * uN 120 ^ 395 + (6 : ℂ) * uN 120 ^ 399 + (-4 : ℂ) * uN 120 ^ 403 + (2 : ℂ) * uN 120 ^ 411 + (-4 : ℂ) * uN 120 ^ 415 + (4 : ℂ) * uN 120 ^ 419 + (-2 : ℂ) * uN 120 ^ 423 + (2 : ℂ) * uN 120 ^ 431 + (-2 : ℂ) * uN 120 ^ 435 + (2 : ℂ) * uN 120 ^ 439) * vth5 1 (dataA 1 1) (dataB 1 1) τ) * phi120
  calc _ = X * ((LerchSums.eta (2 * τ) * 1 * (zeta 60 ^ (-7 : ℤ) * ((Real.sqrt 2 : ℝ) : ℂ) * I * cexp (2 * π * I * (((7 / 60 : ℝ)) : ℂ)) * (zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 0) (dataB 1 0) τ + zeta 30 ^ (-13 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + zeta 5 ^ (2 : ℤ) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 30 ^ (-7 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 5 ^ (-2 : ℤ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ + -zeta 5 * vth5 1 (dataA 1 0) (dataB 1 0) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 15 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((LerchSums.eta (2 * τ) * 1 * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 * 2 * zeta 12 * vth5 1 (dataA 1 0) (dataB 1 0) τ + -(((Real.sin (π / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) * 2 * zeta 12 * vth5 1 (dataA 1 1) (dataB 1 1) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) hd) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) h5)]
        linear_combination (LerchSums.eta (2 * τ) * 1 * (2 * LerchSums.eta τ ^ 2)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_1_4 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (-1 / τ) 4 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ))) 4 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  have hF := (f_triple hτ).2
  have hf0 : LerchSums.eta (-1 / τ / 2) = sqrtBranch (-I * τ) * (((Real.sqrt 2 : ℝ) : ℂ) * LerchSums.eta (2 * τ)) := by
    have := congrFun hF 0; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]; ring
  have hf1 : LerchSums.eta ((-1 / τ + 1) / 2) = sqrtBranch (-I * τ) * LerchSums.eta ((τ + 1) / 2) := by
    have := congrFun hF 1; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]
  have hf2 : LerchSums.eta (2 * (-1 / τ)) = sqrtBranch (-I * τ) * (LerchSums.eta (τ / 2) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    have := congrFun hF 2; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul, inv_sqrt2_c]; ring
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 15 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 4 (-1 / τ) * vth5 1 (dataA 1 4) (dataB 1 4) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 4 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ))
  rw [vth5_S 1 _ _ hτ, sumrow_1_4 hτ, show B5 1 (dataA 1 4) (dataB 1 4) = (-1 / 12 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 1 : ℕ) : ℝ) = 15 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_4_0, M5C_4_1, M5C_4_2, M5C_4_3, M5C_4_4, M5C_4_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 1 4 (-1 / τ) = zeta 16 * LerchSums.eta (((-1 / τ) + 1) / 2) / (2 * LerchSums.eta (-1 / τ) ^ 2) from rfl]
  rw [hf1, hS]
  rw [show multPref 1 4 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  rw [show multPref 1 5 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ + -zeta 5 * vth5 1 (dataA 1 4) (dataB 1 4) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 15 : ℝ) : ℂ) * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 4) (dataB 1 4) τ + ((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 5) (dataB 1 5) τ)) := by
    rw [sqrt15_c]
    simp only [sq2_120, sq5_120, sin1_120, sin2_120, sq3_120]
    rw [u_zpow 120 30 116 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 44 (11) (0) (by push_cast; field_simp; ring), u_zpow 120 30 68 (-13) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 92 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 48 (2) (0) (by push_cast; field_simp; ring), u_zpow 120 5 72 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 96 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 120 5 24 (0) (by push_cast; field_simp; ring), u_e 120 110 (-1 / 12 : ℝ) (-1) (by push_cast; ring)]
    rw [I_120]
    linear_combination (((-1 : ℂ) * uN 120 ^ 64 + (1 : ℂ) * uN 120 ^ 68 + (-1 : ℂ) * uN 120 ^ 72 + (2 : ℂ) * uN 120 ^ 76 + (-2 : ℂ) * uN 120 ^ 80 + (1 : ℂ) * uN 120 ^ 84 + (1 : ℂ) * uN 120 ^ 88 + (-1 : ℂ) * uN 120 ^ 92 + (2 : ℂ) * uN 120 ^ 96 + (-2 : ℂ) * uN 120 ^ 100 + (2 : ℂ) * uN 120 ^ 104 + (1 : ℂ) * uN 120 ^ 124 + (-1 : ℂ) * uN 120 ^ 128 + (1 : ℂ) * uN 120 ^ 132 + (-1 : ℂ) * uN 120 ^ 136 + (1 : ℂ) * uN 120 ^ 140 + (-3 : ℂ) * uN 120 ^ 148 + (3 : ℂ) * uN 120 ^ 152 + (-3 : ℂ) * uN 120 ^ 156 + (1 : ℂ) * uN 120 ^ 160 + (-1 : ℂ) * uN 120 ^ 164 + (-2 : ℂ) * uN 120 ^ 168 + (4 : ℂ) * uN 120 ^ 172 + (-4 : ℂ) * uN 120 ^ 176 + (2 : ℂ) * uN 120 ^ 180 + (2 : ℂ) * uN 120 ^ 192 + (-3 : ℂ) * uN 120 ^ 196 + (3 : ℂ) * uN 120 ^ 200 + (-1 : ℂ) * uN 120 ^ 204 + (2 : ℂ) * uN 120 ^ 208 + (-2 : ℂ) * uN 120 ^ 212 + (1 : ℂ) * uN 120 ^ 216 + (1 : ℂ) * uN 120 ^ 220 + (-1 : ℂ) * uN 120 ^ 224 + (2 : ℂ) * uN 120 ^ 228 + (-4 : ℂ) * uN 120 ^ 232 + (4 : ℂ) * uN 120 ^ 236 + (-2 : ℂ) * uN 120 ^ 240 + (-2 : ℂ) * uN 120 ^ 244 + (2 : ℂ) * uN 120 ^ 248 + (-4 : ℂ) * uN 120 ^ 252 + (2 : ℂ) * uN 120 ^ 256 + (-2 : ℂ) * uN 120 ^ 260 + (-2 : ℂ) * uN 120 ^ 264 + (2 : ℂ) * uN 120 ^ 268 + (-2 : ℂ) * uN 120 ^ 272 + (2 : ℂ) * uN 120 ^ 304 + (-2 : ℂ) * uN 120 ^ 308 + (2 : ℂ) * uN 120 ^ 312 + (2 : ℂ) * uN 120 ^ 324 + (-2 : ℂ) * uN 120 ^ 328 + (2 : ℂ) * uN 120 ^ 332) * vth5 1 (dataA 1 4) (dataB 1 4) τ + ((-1 : ℂ) * uN 120 ^ 52 + (1 : ℂ) * uN 120 ^ 56 + (-1 : ℂ) * uN 120 ^ 60 + (2 : ℂ) * uN 120 ^ 64 + (-2 : ℂ) * uN 120 ^ 68 + (1 : ℂ) * uN 120 ^ 72 + (1 : ℂ) * uN 120 ^ 76 + (-1 : ℂ) * uN 120 ^ 80 + (2 : ℂ) * uN 120 ^ 84 + (-2 : ℂ) * uN 120 ^ 88 + (2 : ℂ) * uN 120 ^ 92 + (1 : ℂ) * uN 120 ^ 112 + (-1 : ℂ) * uN 120 ^ 116 + (1 : ℂ) * uN 120 ^ 120 + (-2 : ℂ) * uN 120 ^ 124 + (2 : ℂ) * uN 120 ^ 128 + (-1 : ℂ) * uN 120 ^ 132 + (-1 : ℂ) * uN 120 ^ 136 + (1 : ℂ) * uN 120 ^ 140 + (-2 : ℂ) * uN 120 ^ 144 + (3 : ℂ) * uN 120 ^ 148 + (-4 : ℂ) * uN 120 ^ 152 + (2 : ℂ) * uN 120 ^ 156 + (-1 : ℂ) * uN 120 ^ 160 + (2 : ℂ) * uN 120 ^ 164 + (-1 : ℂ) * uN 120 ^ 168 + (-1 : ℂ) * uN 120 ^ 172 + (3 : ℂ) * uN 120 ^ 176 + (-2 : ℂ) * uN 120 ^ 180 + (4 : ℂ) * uN 120 ^ 184 + (-3 : ℂ) * uN 120 ^ 188 + (2 : ℂ) * uN 120 ^ 192 + (2 : ℂ) * uN 120 ^ 196 + (-3 : ℂ) * uN 120 ^ 200 + (4 : ℂ) * uN 120 ^ 204 + (-3 : ℂ) * uN 120 ^ 208 + (1 : ℂ) * uN 120 ^ 212 + (1 : ℂ) * uN 120 ^ 216 + (-4 : ℂ) * uN 120 ^ 220 + (4 : ℂ) * uN 120 ^ 224 + (-4 : ℂ) * uN 120 ^ 228 + (-2 : ℂ) * uN 120 ^ 240 + (2 : ℂ) * uN 120 ^ 244 + (-2 : ℂ) * uN 120 ^ 248 + (-2 : ℂ) * uN 120 ^ 256 + (4 : ℂ) * uN 120 ^ 260 + (-4 : ℂ) * uN 120 ^ 264 + (2 : ℂ) * uN 120 ^ 268 + (-2 : ℂ) * uN 120 ^ 276 + (6 : ℂ) * uN 120 ^ 280 + (-6 : ℂ) * uN 120 ^ 284 + (4 : ℂ) * uN 120 ^ 288 + (-2 : ℂ) * uN 120 ^ 296 + (4 : ℂ) * uN 120 ^ 300 + (-4 : ℂ) * uN 120 ^ 304 + (2 : ℂ) * uN 120 ^ 308 + (-2 : ℂ) * uN 120 ^ 316 + (2 : ℂ) * uN 120 ^ 320 + (-2 : ℂ) * uN 120 ^ 324) * vth5 1 (dataA 1 5) (dataB 1 5) τ) * phi120
  calc _ = X * ((LerchSums.eta ((τ + 1) / 2) * zeta 16 * (1 * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 5 ^ (-1 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (11 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ + -zeta 5 * vth5 1 (dataA 1 4) (dataB 1 4) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 15 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((LerchSums.eta ((τ + 1) / 2) * zeta 16 * (2 * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 4) (dataB 1 4) τ + ((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 5) (dataB 1 5) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) hd) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) h5)]
        linear_combination (LerchSums.eta ((τ + 1) / 2) * zeta 16 * (2 * LerchSums.eta τ ^ 2)) * key
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Hrow_1_5 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (-1 / τ) 5 = (sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ))) 5 := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
  have hS := (LerchSums.eta_T_and_S τ hτ).2
  have hF := (f_triple hτ).2
  have hf0 : LerchSums.eta (-1 / τ / 2) = sqrtBranch (-I * τ) * (((Real.sqrt 2 : ℝ) : ℂ) * LerchSums.eta (2 * τ)) := by
    have := congrFun hF 0; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]; ring
  have hf1 : LerchSums.eta ((-1 / τ + 1) / 2) = sqrtBranch (-I * τ) * LerchSums.eta ((τ + 1) / 2) := by
    have := congrFun hF 1; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul]
  have hf2 : LerchSums.eta (2 * (-1 / τ)) = sqrtBranch (-I * τ) * (LerchSums.eta (τ / 2) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    have := congrFun hF 2; simp [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    rw [this, neg_mul, inv_sqrt2_c]; ring
  set X := sqrtBranch (-I * τ) with hXdef
  have hX : X ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hX0 : X ≠ 0 := fun h => hτ0 (by rw [h] at hX; linear_combination (-I) * hX + τ * Complex.I_sq)
  have hη := LerchSums.eta_ne_zero τ hτ
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hd : ((Real.sqrt 15 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hz8 : zeta 8 ≠ 0 := Complex.exp_ne_zero _
  have hz12 : zeta 12 ≠ 0 := Complex.exp_ne_zero _
  have hz16 : zeta 16 ≠ 0 := Complex.exp_ne_zero _
  have hz60 : zeta 60 ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 5 (-1 / τ) * vth5 1 (dataA 1 5) (dataB 1 5) (-1 / τ) = X * ((2 / ((Real.sqrt 5 : ℝ) : ℂ)) * ∑ k, M5C 5 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ))
  rw [vth5_S 1 _ _ hτ, sumrow_1_5 hτ, show B5 1 (dataA 1 5) (dataB 1 5) = (-1 / 12 : ℝ) by rw [B5_c]; norm_num [dataA, dataB, detSecond],
    show ((5 * detSecond 1 : ℕ) : ℝ) = 15 by norm_num [detSecond], ← hX]
  rw [Fin.sum_univ_six, M5C_5_0, M5C_5_1, M5C_5_2, M5C_5_3, M5C_5_4, M5C_5_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 1 5 (-1 / τ) = zeta 16 * LerchSums.eta (((-1 / τ) + 1) / 2) / (2 * LerchSums.eta (-1 / τ) ^ 2) from rfl]
  rw [hf1, hS]
  rw [show multPref 1 4 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  rw [show multPref 1 5 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have key : 1 * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + zeta 5 * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 5 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ) * ((Real.sqrt 5 : ℝ) : ℂ) = ((Real.sqrt 15 : ℝ) : ℂ) * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 4) (dataB 1 4) τ + -((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 5) (dataB 1 5) τ)) := by
    rw [sqrt15_c]
    simp only [sq2_120, sq5_120, sin1_120, sin2_120, sq3_120]
    rw [u_zpow 120 30 116 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 44 (11) (0) (by push_cast; field_simp; ring), u_zpow 120 30 68 (-13) (-1) (by push_cast; field_simp; ring), u_zpow 120 30 92 (-7) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 48 (2) (0) (by push_cast; field_simp; ring), u_zpow 120 5 72 (-2) (-1) (by push_cast; field_simp; ring), u_zpow 120 5 96 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 120 5 24 (0) (by push_cast; field_simp; ring), u_e 120 110 (-1 / 12 : ℝ) (-1) (by push_cast; ring)]
    rw [I_120]
    linear_combination (((-1 : ℂ) * uN 120 ^ 52 + (1 : ℂ) * uN 120 ^ 56 + (-1 : ℂ) * uN 120 ^ 60 + (2 : ℂ) * uN 120 ^ 64 + (-2 : ℂ) * uN 120 ^ 68 + (1 : ℂ) * uN 120 ^ 72 + (1 : ℂ) * uN 120 ^ 76 + (-1 : ℂ) * uN 120 ^ 80 + (2 : ℂ) * uN 120 ^ 84 + (-2 : ℂ) * uN 120 ^ 88 + (2 : ℂ) * uN 120 ^ 92 + (1 : ℂ) * uN 120 ^ 112 + (-1 : ℂ) * uN 120 ^ 116 + (1 : ℂ) * uN 120 ^ 120 + (-2 : ℂ) * uN 120 ^ 124 + (2 : ℂ) * uN 120 ^ 128 + (-1 : ℂ) * uN 120 ^ 132 + (-1 : ℂ) * uN 120 ^ 136 + (1 : ℂ) * uN 120 ^ 140 + (-2 : ℂ) * uN 120 ^ 144 + (3 : ℂ) * uN 120 ^ 148 + (-4 : ℂ) * uN 120 ^ 152 + (2 : ℂ) * uN 120 ^ 156 + (-1 : ℂ) * uN 120 ^ 160 + (2 : ℂ) * uN 120 ^ 164 + (-1 : ℂ) * uN 120 ^ 168 + (-1 : ℂ) * uN 120 ^ 172 + (3 : ℂ) * uN 120 ^ 176 + (-2 : ℂ) * uN 120 ^ 180 + (4 : ℂ) * uN 120 ^ 184 + (-3 : ℂ) * uN 120 ^ 188 + (2 : ℂ) * uN 120 ^ 192 + (2 : ℂ) * uN 120 ^ 196 + (-3 : ℂ) * uN 120 ^ 200 + (4 : ℂ) * uN 120 ^ 204 + (-3 : ℂ) * uN 120 ^ 208 + (1 : ℂ) * uN 120 ^ 212 + (1 : ℂ) * uN 120 ^ 216 + (-4 : ℂ) * uN 120 ^ 220 + (4 : ℂ) * uN 120 ^ 224 + (-4 : ℂ) * uN 120 ^ 228 + (-2 : ℂ) * uN 120 ^ 240 + (2 : ℂ) * uN 120 ^ 244 + (-2 : ℂ) * uN 120 ^ 248 + (-2 : ℂ) * uN 120 ^ 256 + (4 : ℂ) * uN 120 ^ 260 + (-4 : ℂ) * uN 120 ^ 264 + (2 : ℂ) * uN 120 ^ 268 + (-2 : ℂ) * uN 120 ^ 276 + (6 : ℂ) * uN 120 ^ 280 + (-6 : ℂ) * uN 120 ^ 284 + (4 : ℂ) * uN 120 ^ 288 + (-2 : ℂ) * uN 120 ^ 296 + (4 : ℂ) * uN 120 ^ 300 + (-4 : ℂ) * uN 120 ^ 304 + (2 : ℂ) * uN 120 ^ 308 + (-2 : ℂ) * uN 120 ^ 316 + (2 : ℂ) * uN 120 ^ 320 + (-2 : ℂ) * uN 120 ^ 324) * vth5 1 (dataA 1 4) (dataB 1 4) τ + ((1 : ℂ) * uN 120 ^ 64 + (-1 : ℂ) * uN 120 ^ 68 + (1 : ℂ) * uN 120 ^ 72 + (-2 : ℂ) * uN 120 ^ 76 + (2 : ℂ) * uN 120 ^ 80 + (-1 : ℂ) * uN 120 ^ 84 + (-1 : ℂ) * uN 120 ^ 88 + (1 : ℂ) * uN 120 ^ 92 + (-2 : ℂ) * uN 120 ^ 96 + (2 : ℂ) * uN 120 ^ 100 + (-2 : ℂ) * uN 120 ^ 104 + (-1 : ℂ) * uN 120 ^ 124 + (1 : ℂ) * uN 120 ^ 128 + (-1 : ℂ) * uN 120 ^ 132 + (1 : ℂ) * uN 120 ^ 136 + (-1 : ℂ) * uN 120 ^ 140 + (3 : ℂ) * uN 120 ^ 148 + (-3 : ℂ) * uN 120 ^ 152 + (3 : ℂ) * uN 120 ^ 156 + (-1 : ℂ) * uN 120 ^ 160 + (1 : ℂ) * uN 120 ^ 164 + (2 : ℂ) * uN 120 ^ 168 + (-4 : ℂ) * uN 120 ^ 172 + (4 : ℂ) * uN 120 ^ 176 + (-2 : ℂ) * uN 120 ^ 180 + (-2 : ℂ) * uN 120 ^ 192 + (3 : ℂ) * uN 120 ^ 196 + (-3 : ℂ) * uN 120 ^ 200 + (1 : ℂ) * uN 120 ^ 204 + (-2 : ℂ) * uN 120 ^ 208 + (2 : ℂ) * uN 120 ^ 212 + (-1 : ℂ) * uN 120 ^ 216 + (-1 : ℂ) * uN 120 ^ 220 + (1 : ℂ) * uN 120 ^ 224 + (-2 : ℂ) * uN 120 ^ 228 + (4 : ℂ) * uN 120 ^ 232 + (-4 : ℂ) * uN 120 ^ 236 + (2 : ℂ) * uN 120 ^ 240 + (2 : ℂ) * uN 120 ^ 244 + (-2 : ℂ) * uN 120 ^ 248 + (4 : ℂ) * uN 120 ^ 252 + (-2 : ℂ) * uN 120 ^ 256 + (2 : ℂ) * uN 120 ^ 260 + (2 : ℂ) * uN 120 ^ 264 + (-2 : ℂ) * uN 120 ^ 268 + (2 : ℂ) * uN 120 ^ 272 + (-2 : ℂ) * uN 120 ^ 304 + (2 : ℂ) * uN 120 ^ 308 + (-2 : ℂ) * uN 120 ^ 312 + (-2 : ℂ) * uN 120 ^ 324 + (2 : ℂ) * uN 120 ^ 328 + (-2 : ℂ) * uN 120 ^ 332) * vth5 1 (dataA 1 5) (dataB 1 5) τ) * phi120
  calc _ = X * ((LerchSums.eta ((τ + 1) / 2) * zeta 16 * (1 * I * cexp (2 * π * I * (((-1 / 12 : ℝ)) : ℂ)) * (zeta 30 ^ (-7 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 5 ^ (-2 : ℤ) * vth5 1 (dataA 1 4) (dataB 1 4) τ + zeta 30 ^ (11 : ℤ) * vth5 1 (dataA 1 5) (dataB 1 5) τ + zeta 5 * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 5 ^ (-1 : ℤ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ + -(zeta 30 ^ (-13 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ + -(zeta 5 ^ (2 : ℤ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 15 : ℝ) : ℂ))) := by field_simp; try ring
    _ = X * ((LerchSums.eta ((τ + 1) / 2) * zeta 16 * (2 * (((Real.sin (π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 4) (dataB 1 4) τ + -((Real.sin (2 * π / 5) : ℝ) : ℂ) * 1 * vth5 1 (dataA 1 5) (dataB 1 5) τ))) / (2 * LerchSums.eta τ ^ 2 * ((Real.sqrt 5 : ℝ) : ℂ))) := by
        congr 1
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) hd) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hη)) h5)]
        linear_combination (LerchSums.eta ((τ + 1) / 2) * zeta 16 * (2 * LerchSums.eta τ ^ 2)) * key
    _ = _ := by field_simp; try ring

/-- **Lemma 6.7.7** (`p5:lem:slaw-ledger`).
1. General `S`-law of `ϑ^{(i)}_{a, b}` with `d = |det A_i| ∈ {10, 15}`;
2. Explicit reduction of all `150` pairs `(b_j + p, -a_j)` via `SLedgerEntry` (`88` contributing
   pairs and `62` rule-`(V)` vanishing pairs) and the resulting Gauss-sum identity
   `∑_p ϑ^{(i)}_{b_j + p, -a_j}(τ) = ∑_k Γ_{jk} ϑ^{(i)}_{a_k, b_k}(τ)` with `Γ = SLedgerGamma`;
3. `H_{5, 1}(-1/τ) = √(-iτ) (2/√5) M₅ H_{5, 1}(τ)` and
   `H_{5, 2}(-1/τ) = √(-iτ) (2/√5) M₅ H_{5, 2}(τ)`. -/
theorem S_ledger {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ (i : Fin 2) (a b : Fin 2 → ℝ),
      let d : ℝ := (5 * detSecond i : ℕ)
      vth5 i a b (-1 / τ) =
        (I / (Real.sqrt d : ℂ)) * (-I * τ) * cexp (2 * π * I * (B5 i a b : ℂ)) *
          ∑ p : Fin 5 × Fin (detSecond i), vth5 i (b + discRep i p) (-a) τ) ∧
    (∀ (i : Fin 2) (j : Fin 6) (p : Fin 5 × Fin (detSecond i)),
      match SLedgerEntry i j p with
      | none => vth5 i (dataB i j + discRep i p) (-dataA i j) τ = 0
      | some (k, c) =>
        vth5 i (dataB i j + discRep i p) (-dataA i j) τ =
          c * vth5 i (dataA i k) (dataB i k) τ) ∧
    (∀ (i : Fin 2) (j : Fin 6),
      ∑ p : Fin 5 × Fin (detSecond i), vth5 i (dataB i j + discRep i p) (-dataA i j) τ =
        ∑ k : Fin 6, SLedgerGamma i j k * vth5 i (dataA i k) (dataB i k) τ) ∧
    H51 (-1 / τ) = sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ)) ∧
    H52 (-1 / τ) = sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ)) := by
  have h2 : ∀ (i : Fin 2) (j : Fin 6) (p : Fin 5 × Fin (detSecond i)),
      match SLedgerEntry i j p with
      | none => vth5 i (dataB i j + discRep i p) (-dataA i j) τ = 0
      | some (k, c) =>
        vth5 i (dataB i j + discRep i p) (-dataA i j) τ =
          c * vth5 i (dataA i k) (dataB i k) τ := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun p => slrow_0_0 hτ p
    · exact fun p => slrow_0_1 hτ p
    · exact fun p => slrow_0_2 hτ p
    · exact fun p => slrow_0_3 hτ p
    · exact fun p => slrow_0_4 hτ p
    · exact fun p => slrow_0_5 hτ p
    · exact fun p => slrow_1_0 hτ p
    · exact fun p => slrow_1_1 hτ p
    · exact fun p => slrow_1_2 hτ p
    · exact fun p => slrow_1_3 hτ p
    · exact fun p => slrow_1_4 hτ p
    · exact fun p => slrow_1_5 hτ p
  refine ⟨fun i a b => vth5_S i a b hτ, h2, fun i j => gamma_sum i j _ _ (h2 i j), ?_, ?_⟩
  · funext j
    fin_cases j
    · exact Hrow_0_0 hτ
    · exact Hrow_0_1 hτ
    · exact Hrow_0_2 hτ
    · exact Hrow_0_3 hτ
    · exact Hrow_0_4 hτ
    · exact Hrow_0_5 hτ
  · funext j
    fin_cases j
    · exact Hrow_1_0 hτ
    · exact Hrow_1_1 hτ
    · exact Hrow_1_2 hτ
    · exact Hrow_1_3 hτ
    · exact Hrow_1_4 hτ
    · exact Hrow_1_5 hτ

section CasimirAux5

open Set
open MockTheta.LerchSums (Rab wirtingerU wirtingerUBar)
private lemma uhp_open : IsOpen {τ : ℂ | 0 < τ.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma dbar_contDiffOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (wirtingerUBar f) U := by
  have hd : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
  unfold wirtingerUBar
  exact ((hd.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (hd.clm_apply contDiffOn_const))).div_const _

private lemma wirtingerUBar_congr' {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[nhds τ] g) :
    wirtingerUBar f τ = wirtingerUBar g τ := by
  unfold wirtingerUBar; rw [h.fderiv_eq]

private lemma wirtingerU_congr' {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[nhds τ] g) :
    wirtingerU f τ = wirtingerU g τ := by
  unfold wirtingerU; rw [h.fderiv_eq]

private lemma casimir_congr {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[nhds τ] g) :
    casimirHalf f τ = casimirHalf g τ := by
  have h2 : wirtingerUBar f =ᶠ[nhds τ] wirtingerUBar g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using wirtingerUBar_congr' hw
  unfold casimirHalf
  rw [wirtingerU_congr' h2, wirtingerUBar_congr' h, h.eq_of_nhds]

/-- Linearity of `∂_τ̄` for `-(c₁ f₁ + c₂ f₂)`. -/
private lemma wirtingerUBar_neg_lin' (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {τ : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ τ) (h₂ : DifferentiableAt ℝ f₂ τ) :
    wirtingerUBar (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) τ =
      -(c₁ * wirtingerUBar f₁ τ + c₂ * wirtingerUBar f₂ τ) := by
  have h := ((h₁.hasFDerivAt.const_mul c₁).add (h₂.hasFDerivAt.const_mul c₂)).neg
  unfold wirtingerUBar
  rw [show (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) =
    -((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma wirtingerU_neg_lin' (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {τ : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ τ) (h₂ : DifferentiableAt ℝ f₂ τ) :
    wirtingerU (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) τ =
      -(c₁ * wirtingerU f₁ τ + c₂ * wirtingerU f₂ τ) := by
  have h := ((h₁.hasFDerivAt.const_mul c₁).add (h₂.hasFDerivAt.const_mul c₂)).neg
  unfold wirtingerU
  rw [show (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) =
    -((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The `Ω_{1/2}`-eigenspace (eigenvalue `3/16`) of smooth functions on an open set is closed under
`f ↦ -(c₁ f₁ + c₂ f₂)`. -/
private lemma casimir_neg_lin (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf₁ : ContDiffOn ℝ ∞ f₁ U) (hf₂ : ContDiffOn ℝ ∞ f₂ U)
    (he₁ : ∀ w ∈ U, casimirHalf f₁ w = 3 / 16 * f₁ w)
    (he₂ : ∀ w ∈ U, casimirHalf f₂ w = 3 / 16 * f₂ w) {τ : ℂ} (hτ : τ ∈ U) :
    casimirHalf (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) τ =
      3 / 16 * -(c₁ * f₁ τ + c₂ * f₂ τ) := by
  have d : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g U → ∀ w ∈ U, DifferentiableAt ℝ g w :=
    fun hg w hw ↦ (hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have h2 : wirtingerUBar (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) =ᶠ[nhds τ]
      fun w ↦ -(c₁ * wirtingerUBar f₁ w + c₂ * wirtingerUBar f₂ w) := by
    filter_upwards [hU.mem_nhds hτ] with w hw
      using wirtingerUBar_neg_lin' c₁ c₂ (d hf₁ w hw) (d hf₂ w hw)
  have e₁ := he₁ τ hτ
  have e₂ := he₂ τ hτ
  unfold casimirHalf at e₁ e₂ ⊢
  rw [wirtingerU_congr' h2, wirtingerU_neg_lin' c₁ c₂ (d (dbar_contDiffOn hU hf₁) τ hτ)
    (d (dbar_contDiffOn hU hf₂) τ hτ), wirtingerUBar_neg_lin' c₁ c₂ (d hf₁ τ hτ) (d hf₂ τ hτ)]
  linear_combination (-c₁) * e₁ + (-c₂) * e₂

/-- `∂_τ̄ [f(cτ)] = c (∂_τ̄ f)(cτ)` for real `c`, and likewise for `∂_τ`. -/
private lemma wirtinger_comp_real_mul (c : ℝ) {f : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℝ f ((c : ℂ) * τ)) :
    wirtingerUBar (fun w ↦ f ((c : ℂ) * w)) τ = c * wirtingerUBar f ((c : ℂ) * τ) ∧
    wirtingerU (fun w ↦ f ((c : ℂ) * w)) τ = c * wirtingerU f ((c : ℂ) * τ) := by
  have hl : HasFDerivAt (fun w : ℂ ↦ (c : ℂ) * w) (c • ContinuousLinearMap.id ℝ ℂ) τ := by
    have := (hasFDerivAt_id (𝕜 := ℝ) τ).const_smul c
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [Complex.real_smul]
  have hc : HasFDerivAt (fun w ↦ f ((c : ℂ) * w))
      ((fderiv ℝ f ((c : ℂ) * τ)).comp (c • ContinuousLinearMap.id ℝ ℂ)) τ :=
    hf.hasFDerivAt.comp τ hl
  have hL : ∀ v : ℂ, fderiv ℝ f ((c : ℂ) * τ) ((c : ℂ) * v) = c * fderiv ℝ f ((c : ℂ) * τ) v :=
    fun v ↦ by simpa [Complex.real_smul] using (fderiv ℝ f ((c : ℂ) * τ)).map_smul c v
  unfold wirtingerUBar wirtingerU
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, Complex.real_smul]
  rw [hL 1, hL I]
  constructor <;> ring

/-- `Ω_{1/2}` commutes with real dilations `τ ↦ c τ`, `c > 0`. -/
private lemma casimir_dilate {c : ℝ} (hc : 0 < c) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {τ : ℂ | 0 < τ.im}) {τ : ℂ} (hτ : 0 < τ.im) :
    casimirHalf (fun w ↦ f ((c : ℂ) * w)) τ = casimirHalf f ((c : ℂ) * τ) := by
  have hU := uhp_open
  have hmem : ∀ w : ℂ, 0 < w.im → (c : ℂ) * w ∈ {τ : ℂ | 0 < τ.im} := fun w hw ↦ by
    show 0 < ((c : ℂ) * w).im; simp; positivity
  have d : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g {τ : ℂ | 0 < τ.im} → ∀ w : ℂ, 0 < w.im →
      DifferentiableAt ℝ g ((c : ℂ) * w) :=
    fun hg w hw ↦ (hg.contDiffAt (hU.mem_nhds (hmem w hw))).differentiableAt (by simp)
  have h2 : wirtingerUBar (fun w ↦ f ((c : ℂ) * w)) =ᶠ[nhds τ]
      fun w ↦ (c : ℂ) * wirtingerUBar f ((c : ℂ) * w) := by
    filter_upwards [hU.mem_nhds hτ] with w hw using (wirtinger_comp_real_mul c (d hf w hw)).1
  have hA : wirtingerU (fun w ↦ (c : ℂ) * wirtingerUBar f ((c : ℂ) * w)) τ =
      c * (c * wirtingerU (wirtingerUBar f) ((c : ℂ) * τ)) := by
    have hd := d (dbar_contDiffOn hU hf) τ hτ
    have hcomp : DifferentiableAt ℝ (fun w ↦ wirtingerUBar f ((c : ℂ) * w)) τ :=
      hd.comp τ (by fun_prop)
    have h := hcomp.hasFDerivAt.const_mul (c : ℂ)
    have := (wirtinger_comp_real_mul c hd).2
    unfold wirtingerU at this ⊢
    rw [show fderiv ℝ (fun w ↦ (c : ℂ) * wirtingerUBar f ((c : ℂ) * w)) τ = _ from h.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← this]; ring
  unfold casimirHalf
  rw [wirtingerU_congr' h2, hA, (wirtinger_comp_real_mul c (d hf τ hτ)).1]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  push_cast; ring


/-- Linearity of `∂_τ̄` for `c₁ f₁ + c₂ f₂`. -/
private lemma wirtingerUBar_lin (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {τ : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ τ) (h₂ : DifferentiableAt ℝ f₂ τ) :
    wirtingerUBar (fun w ↦ c₁ * f₁ w + c₂ * f₂ w) τ =
      c₁ * wirtingerUBar f₁ τ + c₂ * wirtingerUBar f₂ τ := by
  have h := (h₁.hasFDerivAt.const_mul c₁).add (h₂.hasFDerivAt.const_mul c₂)
  unfold wirtingerUBar
  rw [show (fun w ↦ c₁ * f₁ w + c₂ * f₂ w) =
    ((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma wirtingerU_lin (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {τ : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ τ) (h₂ : DifferentiableAt ℝ f₂ τ) :
    wirtingerU (fun w ↦ c₁ * f₁ w + c₂ * f₂ w) τ =
      c₁ * wirtingerU f₁ τ + c₂ * wirtingerU f₂ τ := by
  have h := (h₁.hasFDerivAt.const_mul c₁).add (h₂.hasFDerivAt.const_mul c₂)
  unfold wirtingerU
  rw [show (fun w ↦ c₁ * f₁ w + c₂ * f₂ w) =
    ((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Smooth `Ω_{1/2}`-eigenfunctions (eigenvalue `3/16`) on `ℍ`. -/
private def Eig5 (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f {τ : ℂ | 0 < τ.im} ∧
    ∀ w ∈ {τ : ℂ | 0 < τ.im}, casimirHalf f w = 3 / 16 * f w

private lemma Eig5.lin (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} (h₁ : Eig5 f₁) (h₂ : Eig5 f₂) :
    Eig5 (fun w ↦ c₁ * f₁ w + c₂ * f₂ w) := by
  have hU := uhp_open
  refine ⟨(contDiffOn_const.mul h₁.1).add (contDiffOn_const.mul h₂.1), fun τ hτ => ?_⟩
  have d : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g {τ : ℂ | 0 < τ.im} → ∀ w ∈ {τ : ℂ | 0 < τ.im},
      DifferentiableAt ℝ g w :=
    fun hg w hw ↦ (hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have h2 : wirtingerUBar (fun w ↦ c₁ * f₁ w + c₂ * f₂ w) =ᶠ[nhds τ]
      fun w ↦ c₁ * wirtingerUBar f₁ w + c₂ * wirtingerUBar f₂ w := by
    filter_upwards [hU.mem_nhds hτ] with w hw
      using wirtingerUBar_lin c₁ c₂ (d h₁.1 w hw) (d h₂.1 w hw)
  have e₁ := h₁.2 τ hτ
  have e₂ := h₂.2 τ hτ
  unfold casimirHalf at e₁ e₂ ⊢
  rw [wirtingerU_congr' h2, wirtingerU_lin c₁ c₂ (d (dbar_contDiffOn hU h₁.1) τ hτ)
    (d (dbar_contDiffOn hU h₂.1) τ hτ), wirtingerUBar_lin c₁ c₂ (d h₁.1 τ hτ) (d h₂.1 τ hτ)]
  linear_combination c₁ * e₁ + c₂ * e₂

private lemma Eig5.congr {f g : ℂ → ℂ} (hf : Eig5 f) (h : ∀ w, g w = f w) : Eig5 g := by
  rw [show g = f from funext h]; exact hf

private lemma Eig5_R30 {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    Eig5 (fun w ↦ Rab a b (30 * w)) := by
  have hs : ContDiffOn ℝ ∞ (fun w ↦ Rab a b (30 * w)) {τ : ℂ | 0 < τ.im} := by
    refine (LerchSums.Rab_casimir_eigen ha b).1.comp
      ((by fun_prop : ContDiff ℝ ∞ (fun w : ℂ ↦ (30 : ℂ) * w)).contDiffOn) ?_
    intro w hw; show 0 < ((30 : ℂ) * w).im; simp; exact hw
  refine ⟨hs, fun w hw => ?_⟩
  have h := casimir_dilate (c := 30) (by norm_num) (LerchSums.Rab_casimir_eigen ha b).1 hw
  simp only [Complex.ofReal_ofNat] at h
  rw [h, (LerchSums.Rab_casimir_eigen ha b).2 _ (by show 0 < ((30 : ℂ) * w).im; simp; exact hw)]

set_option linter.style.longLine false in
private lemma G51_canon (w : ℂ) :
    G51 w 0 = (zeta 12) * Rab (1 / 30) (5 / 2) (30 * w) + (zeta 12 ^ (-1 : ℤ)) * Rab (11 / 30) (5 / 2) (30 * w) ∧
    G51 w 1 = (zeta 12) * Rab (13 / 30) (5 / 2) (30 * w) + (zeta 12 ^ (-1 : ℤ)) * Rab (23 / 30) (5 / 2) (30 * w) ∧
    G51 w 2 = 1 * ((-(1 / 2)) * Rab (19 / 60) (0) (30 * w) + (-(1 / 2)) * Rab (29 / 60) (0) (30 * w)) + 1 * ((1 / 2) * Rab (49 / 60) (0) (30 * w) + (1 / 2) * Rab (59 / 60) (0) (30 * w)) ∧
    G51 w 3 = 1 * ((-(1 / 2)) * Rab (13 / 60) (0) (30 * w) + (-(1 / 2)) * Rab (23 / 60) (0) (30 * w)) + 1 * ((1 / 2) * Rab (43 / 60) (0) (30 * w) + (1 / 2) * Rab (53 / 60) (0) (30 * w)) ∧
    G51 w 4 = 1 * ((1 / 2 * zeta 24 ^ (-5 : ℤ)) * Rab (19 / 60) (5 / 2) (30 * w) + (1 / 2 * zeta 24 ^ (5 : ℤ)) * Rab (29 / 60) (5 / 2) (30 * w)) + 1 * ((1 / 2 * zeta 24) * Rab (49 / 60) (5 / 2) (30 * w) + (1 / 2 * zeta 24 ^ (-1 : ℤ)) * Rab (59 / 60) (5 / 2) (30 * w)) ∧
    G51 w 5 = 1 * ((1 / 2 * zeta 24) * Rab (13 / 60) (5 / 2) (30 * w) + (1 / 2 * zeta 24 ^ (-1 : ℤ)) * Rab (23 / 60) (5 / 2) (30 * w)) + 1 * ((1 / 2 * zeta 24 ^ (-5 : ℤ)) * Rab (43 / 60) (5 / 2) (30 * w) + (1 / 2 * zeta 24 ^ (5 : ℤ)) * Rab (53 / 60) (5 / 2) (30 * w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [G51] <;> ring

set_option linter.style.longLine false in
private lemma Eig5_G51 (j : Fin 6) : Eig5 (fun w ↦ G51 w j) := by
  fin_cases j
  · exact (Eig5.lin (zeta 12) (zeta 12 ^ (-1 : ℤ)) (Eig5_R30 (a := 1 / 30) (by norm_num) (5 / 2)) (Eig5_R30 (a := 11 / 30) (by norm_num) (5 / 2))).congr fun w => (G51_canon w).1
  · exact (Eig5.lin (zeta 12) (zeta 12 ^ (-1 : ℤ)) (Eig5_R30 (a := 13 / 30) (by norm_num) (5 / 2)) (Eig5_R30 (a := 23 / 30) (by norm_num) (5 / 2))).congr fun w => (G51_canon w).2.1
  · exact (Eig5.lin 1 1 (Eig5.lin (-(1 / 2)) (-(1 / 2)) (Eig5_R30 (a := 19 / 60) (by norm_num) (0)) (Eig5_R30 (a := 29 / 60) (by norm_num) (0))) (Eig5.lin (1 / 2) (1 / 2) (Eig5_R30 (a := 49 / 60) (by norm_num) (0)) (Eig5_R30 (a := 59 / 60) (by norm_num) (0)))).congr fun w => (G51_canon w).2.2.1
  · exact (Eig5.lin 1 1 (Eig5.lin (-(1 / 2)) (-(1 / 2)) (Eig5_R30 (a := 13 / 60) (by norm_num) (0)) (Eig5_R30 (a := 23 / 60) (by norm_num) (0))) (Eig5.lin (1 / 2) (1 / 2) (Eig5_R30 (a := 43 / 60) (by norm_num) (0)) (Eig5_R30 (a := 53 / 60) (by norm_num) (0)))).congr fun w => (G51_canon w).2.2.2.1
  · exact (Eig5.lin 1 1 (Eig5.lin (1 / 2 * zeta 24 ^ (-5 : ℤ)) (1 / 2 * zeta 24 ^ (5 : ℤ)) (Eig5_R30 (a := 19 / 60) (by norm_num) (5 / 2)) (Eig5_R30 (a := 29 / 60) (by norm_num) (5 / 2))) (Eig5.lin (1 / 2 * zeta 24) (1 / 2 * zeta 24 ^ (-1 : ℤ)) (Eig5_R30 (a := 49 / 60) (by norm_num) (5 / 2)) (Eig5_R30 (a := 59 / 60) (by norm_num) (5 / 2)))).congr fun w => (G51_canon w).2.2.2.2.1
  · exact (Eig5.lin 1 1 (Eig5.lin (1 / 2 * zeta 24) (1 / 2 * zeta 24 ^ (-1 : ℤ)) (Eig5_R30 (a := 13 / 60) (by norm_num) (5 / 2)) (Eig5_R30 (a := 23 / 60) (by norm_num) (5 / 2))) (Eig5.lin (1 / 2 * zeta 24 ^ (-5 : ℤ)) (1 / 2 * zeta 24 ^ (5 : ℤ)) (Eig5_R30 (a := 43 / 60) (by norm_num) (5 / 2)) (Eig5_R30 (a := 53 / 60) (by norm_num) (5 / 2)))).congr fun w => (G51_canon w).2.2.2.2.2

/-- `Ω_{1/2}(F - G) = (3/16)(F - G)` for `F` holomorphic and `G` a smooth eigenfunction. -/
private lemma casimir_holo_sub {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ w ∈ U, DifferentiableAt ℂ F w) (hG : ContDiffOn ℝ ∞ G U) {τ : ℂ} (hτ : τ ∈ U)
    (he : casimirHalf G τ = 3 / 16 * G τ) :
    casimirHalf (fun w ↦ F w - G w) τ = 3 / 16 * (F τ - G τ) := by
  have dG : ∀ w ∈ U, DifferentiableAt ℝ G w :=
    fun w hw ↦ (hG.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have h2 : wirtingerUBar (fun w ↦ F w - G w) =ᶠ[nhds τ] fun w ↦ -wirtingerUBar G w := by
    filter_upwards [hU.mem_nhds hτ] with w hw
    have h := ((hF w hw).hasFDerivAt.restrictScalars ℝ).sub (dG w hw).hasFDerivAt
    unfold wirtingerUBar
    rw [show (fun w ↦ F w - G w) = F - G from rfl, h.fderiv]
    have h0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hF w hw)
    unfold wirtingerUBar at h0
    rw [← (hF w hw).fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.sub_apply]
    linear_combination h0
  have h3 : wirtingerU (fun w ↦ -wirtingerUBar G w) τ = -wirtingerU (wirtingerUBar G) τ := by
    unfold wirtingerU
    rw [show (fun w ↦ -wirtingerUBar G w) = -wirtingerUBar G from rfl, fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply]; ring
  unfold casimirHalf at he ⊢
  have h0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hF τ hτ)
  rw [wirtingerU_congr' h2, h3, h2.eq_of_nhds]
  linear_combination -he

private lemma holo_comp {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {q : ℂ | ‖q‖ < 1}) {g : ℂ → ℂ}
    {τ : ℂ} (hg : DifferentiableAt ℂ g τ) (hgn : ‖g τ‖ < 1) :
    DifferentiableAt ℂ (fun w ↦ F (g w)) τ :=
  ((hF.differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hgn))).comp τ hg

private lemma norm_qp {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 ∧ ‖cexp (π * I * τ)‖ < 1 ∧ ‖-cexp (π * I * τ)‖ < 1 := by
  have h1 : ‖cexp (2 * π * I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : (2 * (π : ℂ) * I * τ).re = -(2 * π * τ.im) := by simp [Complex.mul_re]
    rw [this]; nlinarith [Real.pi_pos]
  have h2 : ‖cexp (π * I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : ((π : ℂ) * I * τ).re = -(π * τ.im) := by simp [Complex.mul_re]
    rw [this]; nlinarith [Real.pi_pos]
  exact ⟨h1, h2, by rw [norm_neg]; exact h2⟩

private lemma F5_holo {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) :
    DifferentiableAt ℂ (fun w ↦ F51 w j) τ ∧ DifferentiableAt ℂ (fun w ↦ F52 w j) τ := by
  obtain ⟨d0, d1, dF0, dF1, dp0, dp1, dh0, dh1, -, -⟩ := analyticAt
  obtain ⟨hq, hp, hmp⟩ := norm_qp hτ
  have eq : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) τ := by fun_prop
  have ep : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (π * I * w)) τ := by fun_prop
  have emp : DifferentiableAt ℂ (fun w : ℂ ↦ -cexp (π * I * w)) τ := by fun_prop
  have ec : ∀ c : ℂ, DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * c * w)) τ :=
    fun c => by fun_prop
  fin_cases j
  · exact ⟨(ec _).mul (holo_comp d0 eq hq), ((ec _).const_mul 2).mul (holo_comp dp0 eq hq)⟩
  · exact ⟨(ec _).mul (holo_comp d1 eq hq), ((ec _).const_mul 2).mul (holo_comp dp1 eq hq)⟩
  · exact ⟨(ec _).mul ((holo_comp dF0 ep hp).const_add (-1)), (ec _).mul (holo_comp dh0 emp hmp)⟩
  · exact ⟨(ec _).mul (holo_comp dF1 ep hp), (ec _).neg.mul (holo_comp dh1 emp hmp)⟩
  · exact ⟨(ec _).mul ((holo_comp dF0 emp hmp).const_add (-1)), (ec _).mul (holo_comp dh0 ep hp)⟩
  · exact ⟨(ec _).mul (holo_comp dF1 emp hmp), (ec _).mul (holo_comp dh1 ep hp)⟩

private lemma H5_eig (i : Fin 2) (j : Fin 6) :
    Eig5 (fun w ↦ (if i = 0 then H51 w else H52 w) j) := by
  have hU := uhp_open
  have hG : Eig5 (fun w ↦ (if i = 0 then G51 w else G52 w) j) := by
    fin_cases i
    · exact Eig5_G51 j
    · exact (Eig5.lin (-1) 0 (Eig5_G51 j) (Eig5_G51 j)).congr fun w => by simp [G52]
  have hFd : ∀ w ∈ {τ : ℂ | 0 < τ.im}, DifferentiableAt ℂ (fun w ↦ (if i = 0 then F51 w else F52 w) j) w := by
    intro w hw; fin_cases i
    · exact (F5_holo hw j).1
    · exact (F5_holo hw j).2
  have hdo : DifferentiableOn ℂ (fun w ↦ (if i = 0 then F51 w else F52 w) j) {τ : ℂ | 0 < τ.im} :=
    fun w hw ↦ (hFd w hw).differentiableWithinAt
  have hFs : ContDiffOn ℝ ∞ (fun w ↦ (if i = 0 then F51 w else F52 w) j) {τ : ℂ | 0 < τ.im} :=
    (hdo.contDiffOn hU).restrict_scalars ℝ
  have hHFG : ∀ w ∈ {τ : ℂ | 0 < τ.im}, (if i = 0 then H51 w else H52 w) j =
      (if i = 0 then F51 w else F52 w) j - (if i = 0 then G51 w else G52 w) j := by
    intro w hw
    fin_cases i
    · have := congrFun (F51_eq hw) j; simp only [Pi.add_apply] at this; simp [this]
    · have := congrFun (F52_eq hw) j; simp only [Pi.add_apply] at this; simp [this]
  refine ⟨(hFs.sub hG.1).congr hHFG, fun τ hτ => ?_⟩
  have heq : (fun w ↦ (if i = 0 then H51 w else H52 w) j) =ᶠ[nhds τ]
      fun w ↦ (if i = 0 then F51 w else F52 w) j - (if i = 0 then G51 w else G52 w) j := by
    filter_upwards [hU.mem_nhds hτ] with w hw using hHFG w hw
  rw [casimir_congr heq, casimir_holo_sub hU hFd hG.1 hτ (hG.2 τ hτ)]
  simp only [hHFG τ hτ]



private lemma u240_120 : uN 240 ^ 120 + 1 = 0 := by
  rw [← u_cexp 240 120 (π * I) 0 (by push_cast; ring), Complex.exp_pi_mul_I]; ring

private lemma T5_0_0 : T5 0 0 = zeta 60 ^ (-1 : ℤ) := by simp [T5]
private lemma T5_0_1 : T5 0 1 = 0 := by simp [T5]
private lemma T5_0_2 : T5 0 2 = 0 := by simp [T5]
private lemma T5_0_3 : T5 0 3 = 0 := by simp [T5]
private lemma T5_0_4 : T5 0 4 = 0 := by simp [T5]
private lemma T5_0_5 : T5 0 5 = 0 := by simp [T5]
private lemma T5_1_0 : T5 1 0 = 0 := by simp [T5]
private lemma T5_1_1 : T5 1 1 = zeta 60 ^ (11 : ℤ) := by simp [T5]
private lemma T5_1_2 : T5 1 2 = 0 := by simp [T5]
private lemma T5_1_3 : T5 1 3 = 0 := by simp [T5]
private lemma T5_1_4 : T5 1 4 = 0 := by simp [T5]
private lemma T5_1_5 : T5 1 5 = 0 := by simp [T5]
private lemma T5_2_0 : T5 2 0 = 0 := by simp [T5]
private lemma T5_2_1 : T5 2 1 = 0 := by simp [T5]
private lemma T5_2_2 : T5 2 2 = 0 := by simp [T5]
private lemma T5_2_3 : T5 2 3 = 0 := by simp [T5]
private lemma T5_2_4 : T5 2 4 = zeta 240 ^ (-1 : ℤ) := by simp [T5]
private lemma T5_2_5 : T5 2 5 = 0 := by simp [T5]
private lemma T5_3_0 : T5 3 0 = 0 := by simp [T5]
private lemma T5_3_1 : T5 3 1 = 0 := by simp [T5]
private lemma T5_3_2 : T5 3 2 = 0 := by simp [T5]
private lemma T5_3_3 : T5 3 3 = 0 := by simp [T5]
private lemma T5_3_4 : T5 3 4 = 0 := by simp [T5]
private lemma T5_3_5 : T5 3 5 = zeta 240 ^ (71 : ℤ) := by simp [T5]
private lemma T5_4_0 : T5 4 0 = 0 := by simp [T5]
private lemma T5_4_1 : T5 4 1 = 0 := by simp [T5]
private lemma T5_4_2 : T5 4 2 = zeta 240 ^ (-1 : ℤ) := by simp [T5]
private lemma T5_4_3 : T5 4 3 = 0 := by simp [T5]
private lemma T5_4_4 : T5 4 4 = 0 := by simp [T5]
private lemma T5_4_5 : T5 4 5 = 0 := by simp [T5]
private lemma T5_5_0 : T5 5 0 = 0 := by simp [T5]
private lemma T5_5_1 : T5 5 1 = 0 := by simp [T5]
private lemma T5_5_2 : T5 5 2 = 0 := by simp [T5]
private lemma T5_5_3 : T5 5 3 = zeta 240 ^ (71 : ℤ) := by simp [T5]
private lemma T5_5_4 : T5 5 4 = 0 := by simp [T5]
private lemma T5_5_5 : T5 5 5 = 0 := by simp [T5]

set_option linter.style.longLine false in
private lemma Trow_0_0 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (τ + 1) 0 = (T5 *ᵥ H51 τ) 0 := by
  have hT := (T_rule.1 0 (dataA 0 0) (dataB 0 0) (dataA 0 0 + ![1 / 10, 0]) (T_rule.2.1 (dataA 0 0)) hτ).1
  have hv : vth5 0 (dataA 0 0) (dataB 0 0 + (dataA 0 0 + ![1 / 10, 0])) τ =
      cexp (2 * π * I * ((B5 0 (dataA 0 0) ![1 / 5, 0] : ℝ) : ℂ)) * vth5 0 (dataA 0 0) (dataB 0 0) τ := by
    rw [show dataB 0 0 + (dataA 0 0 + ![1 / 10, 0]) = dataB 0 0 + ![1 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 0 ⟨![1, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 0 (dataA 0 0) - B5 0 (dataA 0 0) (dataA 0 0 + ![1 / 10, 0]) = (-3 / 40 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 0 (dataA 0 0) ![1 / 5, 0] = (1 / 10 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 0 (τ + 1) * vth5 0 (dataA 0 0) (dataB 0 0) (τ + 1) = ∑ k, T5 0 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_0_0, T5_0_1, T5_0_2, T5_0_3, T5_0_4, T5_0_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 0 (τ + 1) = 1 / (2 * LerchSums.eta (τ + 1)) from rfl, hη1,
    show multPref 0 0 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have hc : 1 * 1 * cexp (2 * π * I * (((-3 / 40 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 10 : ℝ) : ℝ) : ℂ)) = zeta 60 ^ (-1 : ℤ) * 1 * cexp (π * I / 12) ^ 1 := by
    rw [u_zpow 240 60 236 (-1) (-1) (by push_cast; field_simp; ring), u_e 240 222 ((-3 / 40 : ℝ)) (-1) (by push_cast; ring), u_e 240 24 ((1 / 10 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination (0) * u240_120
  calc _ = (1 * 1 * cexp (2 * π * I * (((-3 / 40 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 10 : ℝ) : ℝ) : ℂ))) * vth5 0 (dataA 0 0) (dataB 0 0) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by field_simp; try ring
    _ = (zeta 60 ^ (-1 : ℤ) * 1 * cexp (π * I / 12) ^ 1) * vth5 0 (dataA 0 0) (dataB 0 0) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_0_1 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (τ + 1) 1 = (T5 *ᵥ H51 τ) 1 := by
  have hT := (T_rule.1 0 (dataA 0 1) (dataB 0 1) (dataA 0 1 + ![1 / 10, 0]) (T_rule.2.1 (dataA 0 1)) hτ).1
  have hv : vth5 0 (dataA 0 1) (dataB 0 1 + (dataA 0 1 + ![1 / 10, 0])) τ =
      cexp (2 * π * I * ((B5 0 (dataA 0 1) ![2 / 5, 0] : ℝ) : ℂ)) * vth5 0 (dataA 0 1) (dataB 0 1) τ := by
    rw [show dataB 0 1 + (dataA 0 1 + ![1 / 10, 0]) = dataB 0 1 + ![2 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 0 ⟨![2, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 0 (dataA 0 1) - B5 0 (dataA 0 1) (dataA 0 1 + ![1 / 10, 0]) = (-3 / 8 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 0 (dataA 0 1) ![2 / 5, 0] = (3 / 5 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 1 (τ + 1) * vth5 0 (dataA 0 1) (dataB 0 1) (τ + 1) = ∑ k, T5 1 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_1_0, T5_1_1, T5_1_2, T5_1_3, T5_1_4, T5_1_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 1 (τ + 1) = 1 / (2 * LerchSums.eta (τ + 1)) from rfl, hη1,
    show multPref 0 1 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have hc : 1 * 1 * cexp (2 * π * I * (((-3 / 8 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 5 : ℝ) : ℝ) : ℂ)) = zeta 60 ^ (11 : ℤ) * 1 * cexp (π * I / 12) ^ 1 := by
    rw [u_zpow 240 60 44 (11) (0) (by push_cast; field_simp; ring), u_e 240 150 ((-3 / 8 : ℝ)) (-1) (by push_cast; ring), u_e 240 144 ((3 / 5 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination ((-1 : ℂ) * uN 240 ^ 54 + (1 : ℂ) * uN 240 ^ 174) * u240_120
  calc _ = (1 * 1 * cexp (2 * π * I * (((-3 / 8 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 5 : ℝ) : ℝ) : ℂ))) * vth5 0 (dataA 0 1) (dataB 0 1) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by field_simp; try ring
    _ = (zeta 60 ^ (11 : ℤ) * 1 * cexp (π * I / 12) ^ 1) * vth5 0 (dataA 0 1) (dataB 0 1) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_0_2 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (τ + 1) 2 = (T5 *ᵥ H51 τ) 2 := by
  have hT := (T_rule.1 0 (dataA 0 2) (dataB 0 2) (dataA 0 2 + ![1 / 10, 0]) (T_rule.2.1 (dataA 0 2)) hτ).1
  have hv : vth5 0 (dataA 0 2) (dataB 0 2 + (dataA 0 2 + ![1 / 10, 0])) τ =
      cexp (2 * π * I * ((B5 0 (dataA 0 4) ![4 / 5, 1] : ℝ) : ℂ)) * vth5 0 (dataA 0 4) (dataB 0 4) τ := by
    rw [show dataB 0 2 + (dataA 0 2 + ![1 / 10, 0]) = dataB 0 4 + ![4 / 5, 1] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 0 2 = dataA 0 4 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 0 ⟨![4, (-2)], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 0 (dataA 0 2) - B5 0 (dataA 0 2) (dataA 0 2 + ![1 / 10, 0]) = (-11 / 80 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 0 (dataA 0 4) ![4 / 5, 1] = (3 / 10 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 2 (τ + 1) * vth5 0 (dataA 0 2) (dataB 0 2) (τ + 1) = ∑ k, T5 2 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_2_0, T5_2_1, T5_2_2, T5_2_3, T5_2_4, T5_2_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 2 (τ + 1) = 1 / (2 * LerchSums.eta (τ + 1)) from rfl, hη1,
    show multPref 0 4 τ = zeta 8 / (2 * LerchSums.eta τ) from rfl]
  have hc : 1 * 1 * cexp (2 * π * I * (((-11 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 10 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (-1 : ℤ) * zeta 8 * cexp (π * I / 12) ^ 1 := by
    rw [u_zpow 240 240 239 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 240 8 30 (0) (by push_cast; field_simp; ring), u_e 240 207 ((-11 / 80 : ℝ)) (-1) (by push_cast; ring), u_e 240 72 ((3 / 10 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination (0) * u240_120
  calc _ = (1 * 1 * cexp (2 * π * I * (((-11 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 10 : ℝ) : ℝ) : ℂ))) * vth5 0 (dataA 0 4) (dataB 0 4) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by field_simp; try ring
    _ = (zeta 240 ^ (-1 : ℤ) * zeta 8 * cexp (π * I / 12) ^ 1) * vth5 0 (dataA 0 4) (dataB 0 4) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_0_3 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (τ + 1) 3 = (T5 *ᵥ H51 τ) 3 := by
  have hT := (T_rule.1 0 (dataA 0 3) (dataB 0 3) (dataA 0 3 + ![1 / 10, 0]) (T_rule.2.1 (dataA 0 3)) hτ).1
  have hv : vth5 0 (dataA 0 3) (dataB 0 3 + (dataA 0 3 + ![1 / 10, 0])) τ =
      cexp (2 * π * I * ((B5 0 (dataA 0 5) ![1, 2] : ℝ) : ℂ)) * vth5 0 (dataA 0 5) (dataB 0 5) τ := by
    rw [show dataB 0 3 + (dataA 0 3 + ![1 / 10, 0]) = dataB 0 5 + ![1, 2] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 0 3 = dataA 0 5 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 0 ⟨![5, (-4)], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 0 (dataA 0 3) - B5 0 (dataA 0 3) (dataA 0 3 + ![1 / 10, 0]) = (-43 / 80 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 0 (dataA 0 5) ![1, 2] = (1 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 3 (τ + 1) * vth5 0 (dataA 0 3) (dataB 0 3) (τ + 1) = ∑ k, T5 3 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_3_0, T5_3_1, T5_3_2, T5_3_3, T5_3_4, T5_3_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 3 (τ + 1) = 1 / (2 * LerchSums.eta (τ + 1)) from rfl, hη1,
    show multPref 0 5 τ = zeta 8 / (2 * LerchSums.eta τ) from rfl]
  have hc : 1 * 1 * cexp (2 * π * I * (((-43 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (71 : ℤ) * zeta 8 * cexp (π * I / 12) ^ 1 := by
    rw [u_zpow 240 240 71 (71) (0) (by push_cast; field_simp; ring), u_zeta 240 8 30 (0) (by push_cast; field_simp; ring), u_e 240 111 ((-43 / 80 : ℝ)) (-1) (by push_cast; ring), u_e 240 0 ((1 : ℝ)) (1) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination (0) * u240_120
  calc _ = (1 * 1 * cexp (2 * π * I * (((-43 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 : ℝ) : ℝ) : ℂ))) * vth5 0 (dataA 0 5) (dataB 0 5) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by field_simp; try ring
    _ = (zeta 240 ^ (71 : ℤ) * zeta 8 * cexp (π * I / 12) ^ 1) * vth5 0 (dataA 0 5) (dataB 0 5) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_0_4 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (τ + 1) 4 = (T5 *ᵥ H51 τ) 4 := by
  have hT := (T_rule.1 0 (dataA 0 4) (dataB 0 4) (dataA 0 4 + ![1 / 10, 0]) (T_rule.2.1 (dataA 0 4)) hτ).1
  have hv : vth5 0 (dataA 0 4) (dataB 0 4 + (dataA 0 4 + ![1 / 10, 0])) τ =
      cexp (2 * π * I * ((B5 0 (dataA 0 2) ![(-1 / 5), (-1 / 2)] : ℝ) : ℂ)) * vth5 0 (dataA 0 2) (dataB 0 2) τ := by
    rw [show dataB 0 4 + (dataA 0 4 + ![1 / 10, 0]) = dataB 0 2 + ![(-1 / 5), (-1 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 0 4 = dataA 0 2 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 0 ⟨![(-1), 1], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 0 (dataA 0 4) - B5 0 (dataA 0 4) (dataA 0 4 + ![1 / 10, 0]) = (-11 / 80 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 0 (dataA 0 2) ![(-1 / 5), (-1 / 2)] = (1 / 20 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 4 (τ + 1) * vth5 0 (dataA 0 4) (dataB 0 4) (τ + 1) = ∑ k, T5 4 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_4_0, T5_4_1, T5_4_2, T5_4_3, T5_4_4, T5_4_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 4 (τ + 1) = zeta 8 / (2 * LerchSums.eta (τ + 1)) from rfl, hη1,
    show multPref 0 2 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have hc : zeta 8 * 1 * cexp (2 * π * I * (((-11 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 20 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (-1 : ℤ) * 1 * cexp (π * I / 12) ^ 1 := by
    rw [u_zpow 240 240 239 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 240 8 30 (0) (by push_cast; field_simp; ring), u_e 240 207 ((-11 / 80 : ℝ)) (-1) (by push_cast; ring), u_e 240 12 ((1 / 20 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination (0) * u240_120
  calc _ = (zeta 8 * 1 * cexp (2 * π * I * (((-11 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 20 : ℝ) : ℝ) : ℂ))) * vth5 0 (dataA 0 2) (dataB 0 2) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by field_simp; try ring
    _ = (zeta 240 ^ (-1 : ℤ) * 1 * cexp (π * I / 12) ^ 1) * vth5 0 (dataA 0 2) (dataB 0 2) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_0_5 {τ : ℂ} (hτ : 0 < τ.im) :
    H51 (τ + 1) 5 = (T5 *ᵥ H51 τ) 5 := by
  have hT := (T_rule.1 0 (dataA 0 5) (dataB 0 5) (dataA 0 5 + ![1 / 10, 0]) (T_rule.2.1 (dataA 0 5)) hτ).1
  have hv : vth5 0 (dataA 0 5) (dataB 0 5 + (dataA 0 5 + ![1 / 10, 0])) τ =
      cexp (2 * π * I * ((B5 0 (dataA 0 3) ![0, (-3 / 2)] : ℝ) : ℂ)) * vth5 0 (dataA 0 3) (dataB 0 3) τ := by
    rw [show dataB 0 5 + (dataA 0 5 + ![1 / 10, 0]) = dataB 0 3 + ![0, (-3 / 2)] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 0 5 = dataA 0 3 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 0 ⟨![0, 3], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 0 (dataA 0 5) - B5 0 (dataA 0 5) (dataA 0 5 + ![1 / 10, 0]) = (-43 / 80 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 0 (dataA 0 3) ![0, (-3 / 2)] = (3 / 4 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 0 5 (τ + 1) * vth5 0 (dataA 0 5) (dataB 0 5) (τ + 1) = ∑ k, T5 5 k * (multPref 0 k τ * vth5 0 (dataA 0 k) (dataB 0 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_5_0, T5_5_1, T5_5_2, T5_5_3, T5_5_4, T5_5_5]
  simp only [zero_mul, zero_add, add_zero]
  rw [show multPref 0 5 (τ + 1) = zeta 8 / (2 * LerchSums.eta (τ + 1)) from rfl, hη1,
    show multPref 0 3 τ = 1 / (2 * LerchSums.eta τ) from rfl]
  have hc : zeta 8 * 1 * cexp (2 * π * I * (((-43 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 4 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (71 : ℤ) * 1 * cexp (π * I / 12) ^ 1 := by
    rw [u_zpow 240 240 71 (71) (0) (by push_cast; field_simp; ring), u_zeta 240 8 30 (0) (by push_cast; field_simp; ring), u_e 240 111 ((-43 / 80 : ℝ)) (-1) (by push_cast; ring), u_e 240 180 ((3 / 4 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination ((-1 : ℂ) * uN 240 ^ 81 + (1 : ℂ) * uN 240 ^ 201) * u240_120
  calc _ = (zeta 8 * 1 * cexp (2 * π * I * (((-43 / 80 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 4 : ℝ) : ℝ) : ℂ))) * vth5 0 (dataA 0 3) (dataB 0 3) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by field_simp; try ring
    _ = (zeta 240 ^ (71 : ℤ) * 1 * cexp (π * I / 12) ^ 1) * vth5 0 (dataA 0 3) (dataB 0 3) τ / (2 * cexp (π * I / 12) ^ 1 * LerchSums.eta τ ^ 1) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_1_0 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (τ + 1) 0 = (T5 *ᵥ H52 τ) 0 := by
  have hT := (T_rule.1 1 (dataA 1 0) (dataB 1 0) (dataA 1 0 + ![1 / 10, -(1 / 6)]) (T_rule.2.2 (dataA 1 0)) hτ).1
  have hv : vth5 1 (dataA 1 0) (dataB 1 0 + (dataA 1 0 + ![1 / 10, -(1 / 6)])) τ =
      cexp (2 * π * I * ((B5 1 (dataA 1 0) ![1 / 5, 0] : ℝ) : ℂ)) * vth5 1 (dataA 1 0) (dataB 1 0) τ := by
    rw [show dataB 1 0 + (dataA 1 0 + ![1 / 10, -(1 / 6)]) = dataB 1 0 + ![1 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 1 ⟨![1, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 1 (dataA 1 0) - B5 1 (dataA 1 0) (dataA 1 0 + ![1 / 10, -(1 / 6)]) = (-7 / 60 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 1 (dataA 1 0) ![1 / 5, 0] = (1 / 10 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 0 (τ + 1) * vth5 1 (dataA 1 0) (dataB 1 0) (τ + 1) = ∑ k, T5 0 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_0_0, T5_0_1, T5_0_2, T5_0_3, T5_0_4, T5_0_5]
  simp only [zero_mul, zero_add, add_zero]
  have hF := (f_triple hτ).1
  have hfT1 : LerchSums.eta ((τ + 1 + 1) / 2) = zeta 24 * LerchSums.eta (τ / 2) := by
    have := congrFun hF 1; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hfT2 : LerchSums.eta (2 * (τ + 1)) = zeta 12 * LerchSums.eta (2 * τ) := by
    have := congrFun hF 2; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  rw [show multPref 1 0 (τ + 1) = zeta 12 * LerchSums.eta (2 * (τ + 1)) / LerchSums.eta (τ + 1) ^ 2 from rfl]
  rw [hfT2, hη1]
  rw [show multPref 1 0 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
  have hc : zeta 12 * zeta 12 * cexp (2 * π * I * (((-7 / 60 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 10 : ℝ) : ℝ) : ℂ)) = zeta 60 ^ (-1 : ℤ) * zeta 12 * cexp (π * I / 12) ^ 2 := by
    rw [u_zpow 240 60 236 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 240 12 20 (0) (by push_cast; field_simp; ring), u_e 240 212 ((-7 / 60 : ℝ)) (-1) (by push_cast; ring), u_e 240 24 ((1 / 10 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination (0) * u240_120
  calc _ = (zeta 12 * zeta 12 * cexp (2 * π * I * (((-7 / 60 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 10 : ℝ) : ℝ) : ℂ))) * LerchSums.eta (2 * τ) * vth5 1 (dataA 1 0) (dataB 1 0) τ / (1 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by field_simp; try ring
    _ = (zeta 60 ^ (-1 : ℤ) * zeta 12 * cexp (π * I / 12) ^ 2) * LerchSums.eta (2 * τ) * vth5 1 (dataA 1 0) (dataB 1 0) τ / (1 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_1_1 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (τ + 1) 1 = (T5 *ᵥ H52 τ) 1 := by
  have hT := (T_rule.1 1 (dataA 1 1) (dataB 1 1) (dataA 1 1 + ![1 / 10, -(1 / 6)]) (T_rule.2.2 (dataA 1 1)) hτ).1
  have hv : vth5 1 (dataA 1 1) (dataB 1 1 + (dataA 1 1 + ![1 / 10, -(1 / 6)])) τ =
      cexp (2 * π * I * ((B5 1 (dataA 1 1) ![2 / 5, 0] : ℝ) : ℂ)) * vth5 1 (dataA 1 1) (dataB 1 1) τ := by
    rw [show dataB 1 1 + (dataA 1 1 + ![1 / 10, -(1 / 6)]) = dataB 1 1 + ![2 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 1 ⟨![2, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 1 (dataA 1 1) - B5 1 (dataA 1 1) (dataA 1 1 + ![1 / 10, -(1 / 6)]) = (-5 / 12 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 1 (dataA 1 1) ![2 / 5, 0] = (3 / 5 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 1 (τ + 1) * vth5 1 (dataA 1 1) (dataB 1 1) (τ + 1) = ∑ k, T5 1 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_1_0, T5_1_1, T5_1_2, T5_1_3, T5_1_4, T5_1_5]
  simp only [zero_mul, zero_add, add_zero]
  have hF := (f_triple hτ).1
  have hfT1 : LerchSums.eta ((τ + 1 + 1) / 2) = zeta 24 * LerchSums.eta (τ / 2) := by
    have := congrFun hF 1; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hfT2 : LerchSums.eta (2 * (τ + 1)) = zeta 12 * LerchSums.eta (2 * τ) := by
    have := congrFun hF 2; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  rw [show multPref 1 1 (τ + 1) = zeta 12 * LerchSums.eta (2 * (τ + 1)) / LerchSums.eta (τ + 1) ^ 2 from rfl]
  rw [hfT2, hη1]
  rw [show multPref 1 1 τ = zeta 12 * LerchSums.eta (2 * τ) / LerchSums.eta τ ^ 2 from rfl]
  have hc : zeta 12 * zeta 12 * cexp (2 * π * I * (((-5 / 12 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 5 : ℝ) : ℝ) : ℂ)) = zeta 60 ^ (11 : ℤ) * zeta 12 * cexp (π * I / 12) ^ 2 := by
    rw [u_zpow 240 60 44 (11) (0) (by push_cast; field_simp; ring), u_zeta 240 12 20 (0) (by push_cast; field_simp; ring), u_e 240 140 ((-5 / 12 : ℝ)) (-1) (by push_cast; ring), u_e 240 144 ((3 / 5 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination ((-1 : ℂ) * uN 240 ^ 84 + (1 : ℂ) * uN 240 ^ 204) * u240_120
  calc _ = (zeta 12 * zeta 12 * cexp (2 * π * I * (((-5 / 12 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((3 / 5 : ℝ) : ℝ) : ℂ))) * LerchSums.eta (2 * τ) * vth5 1 (dataA 1 1) (dataB 1 1) τ / (1 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by field_simp; try ring
    _ = (zeta 60 ^ (11 : ℤ) * zeta 12 * cexp (π * I / 12) ^ 2) * LerchSums.eta (2 * τ) * vth5 1 (dataA 1 1) (dataB 1 1) τ / (1 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_1_2 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (τ + 1) 2 = (T5 *ᵥ H52 τ) 2 := by
  have hT := (T_rule.1 1 (dataA 1 2) (dataB 1 2) (dataA 1 2 + ![1 / 10, -(1 / 6)]) (T_rule.2.2 (dataA 1 2)) hτ).1
  have hv : vth5 1 (dataA 1 2) (dataB 1 2 + (dataA 1 2 + ![1 / 10, -(1 / 6)])) τ =
      cexp (2 * π * I * ((B5 1 (dataA 1 4) ![2 / 5, 0] : ℝ) : ℂ)) * vth5 1 (dataA 1 4) (dataB 1 4) τ := by
    rw [show dataB 1 2 + (dataA 1 2 + ![1 / 10, -(1 / 6)]) = dataB 1 4 + ![2 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 1 2 = dataA 1 4 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 1 ⟨![2, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 1 (dataA 1 2) - B5 1 (dataA 1 2) (dataA 1 2 + ![1 / 10, -(1 / 6)]) = (-29 / 120 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 1 (dataA 1 4) ![2 / 5, 0] = (2 / 5 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 2 (τ + 1) * vth5 1 (dataA 1 2) (dataB 1 2) (τ + 1) = ∑ k, T5 2 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_2_0, T5_2_1, T5_2_2, T5_2_3, T5_2_4, T5_2_5]
  simp only [zero_mul, zero_add, add_zero]
  have hF := (f_triple hτ).1
  have hfT1 : LerchSums.eta ((τ + 1 + 1) / 2) = zeta 24 * LerchSums.eta (τ / 2) := by
    have := congrFun hF 1; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hfT2 : LerchSums.eta (2 * (τ + 1)) = zeta 12 * LerchSums.eta (2 * τ) := by
    have := congrFun hF 2; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  rw [show multPref 1 2 (τ + 1) = zeta 60 ^ (-1 : ℤ) * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta (τ + 1) ^ 2) from rfl]
  rw [hη1]
  rw [show multPref 1 4 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have hc : zeta 60 ^ (-1 : ℤ) * 1 * cexp (2 * π * I * (((-29 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((2 / 5 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (-1 : ℤ) * zeta 16 * cexp (π * I / 12) ^ 2 := by
    rw [u_zpow 240 240 239 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 240 60 236 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 240 16 15 (0) (by push_cast; field_simp; ring), u_e 240 182 ((-29 / 120 : ℝ)) (-1) (by push_cast; ring), u_e 240 96 ((2 / 5 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination ((-1 : ℂ) * uN 240 ^ 274 + (1 : ℂ) * uN 240 ^ 394) * u240_120
  calc _ = (zeta 60 ^ (-1 : ℤ) * 1 * cexp (2 * π * I * (((-29 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((2 / 5 : ℝ) : ℝ) : ℂ))) * LerchSums.eta ((τ + 1) / 2) * vth5 1 (dataA 1 4) (dataB 1 4) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by field_simp; try ring
    _ = (zeta 240 ^ (-1 : ℤ) * zeta 16 * cexp (π * I / 12) ^ 2) * LerchSums.eta ((τ + 1) / 2) * vth5 1 (dataA 1 4) (dataB 1 4) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_1_3 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (τ + 1) 3 = (T5 *ᵥ H52 τ) 3 := by
  have hT := (T_rule.1 1 (dataA 1 3) (dataB 1 3) (dataA 1 3 + ![1 / 10, -(1 / 6)]) (T_rule.2.2 (dataA 1 3)) hτ).1
  have hv : vth5 1 (dataA 1 3) (dataB 1 3 + (dataA 1 3 + ![1 / 10, -(1 / 6)])) τ =
      cexp (2 * π * I * ((B5 1 (dataA 1 5) ![3 / 5, 0] : ℝ) : ℂ)) * vth5 1 (dataA 1 5) (dataB 1 5) τ := by
    rw [show dataB 1 3 + (dataA 1 3 + ![1 / 10, -(1 / 6)]) = dataB 1 5 + ![3 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 1 3 = dataA 1 5 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 1 ⟨![3, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 1 (dataA 1 3) - B5 1 (dataA 1 3) (dataA 1 3 + ![1 / 10, -(1 / 6)]) = (-77 / 120 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 1 (dataA 1 5) ![3 / 5, 0] = (6 / 5 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 3 (τ + 1) * vth5 1 (dataA 1 3) (dataB 1 3) (τ + 1) = ∑ k, T5 3 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_3_0, T5_3_1, T5_3_2, T5_3_3, T5_3_4, T5_3_5]
  simp only [zero_mul, zero_add, add_zero]
  have hF := (f_triple hτ).1
  have hfT1 : LerchSums.eta ((τ + 1 + 1) / 2) = zeta 24 * LerchSums.eta (τ / 2) := by
    have := congrFun hF 1; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hfT2 : LerchSums.eta (2 * (τ + 1)) = zeta 12 * LerchSums.eta (2 * τ) := by
    have := congrFun hF 2; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  rw [show multPref 1 3 (τ + 1) = zeta 60 ^ (-7 : ℤ) * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta (τ + 1) ^ 2) from rfl]
  rw [hη1]
  rw [show multPref 1 5 τ = zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have hc : zeta 60 ^ (-7 : ℤ) * 1 * cexp (2 * π * I * (((-77 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((6 / 5 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (71 : ℤ) * zeta 16 * cexp (π * I / 12) ^ 2 := by
    rw [u_zpow 240 240 71 (71) (0) (by push_cast; field_simp; ring), u_zpow 240 60 212 (-7) (-1) (by push_cast; field_simp; ring), u_zeta 240 16 15 (0) (by push_cast; field_simp; ring), u_e 240 86 ((-77 / 120 : ℝ)) (-1) (by push_cast; ring), u_e 240 48 ((6 / 5 : ℝ)) (1) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination ((-1 : ℂ) * uN 240 ^ 106 + (1 : ℂ) * uN 240 ^ 226) * u240_120
  calc _ = (zeta 60 ^ (-7 : ℤ) * 1 * cexp (2 * π * I * (((-77 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((6 / 5 : ℝ) : ℝ) : ℂ))) * LerchSums.eta ((τ + 1) / 2) * vth5 1 (dataA 1 5) (dataB 1 5) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by field_simp; try ring
    _ = (zeta 240 ^ (71 : ℤ) * zeta 16 * cexp (π * I / 12) ^ 2) * LerchSums.eta ((τ + 1) / 2) * vth5 1 (dataA 1 5) (dataB 1 5) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_1_4 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (τ + 1) 4 = (T5 *ᵥ H52 τ) 4 := by
  have hT := (T_rule.1 1 (dataA 1 4) (dataB 1 4) (dataA 1 4 + ![1 / 10, -(1 / 6)]) (T_rule.2.2 (dataA 1 4)) hτ).1
  have hv : vth5 1 (dataA 1 4) (dataB 1 4 + (dataA 1 4 + ![1 / 10, -(1 / 6)])) τ =
      cexp (2 * π * I * ((B5 1 (dataA 1 2) ![1 / 5, 0] : ℝ) : ℂ)) * vth5 1 (dataA 1 2) (dataB 1 2) τ := by
    rw [show dataB 1 4 + (dataA 1 4 + ![1 / 10, -(1 / 6)]) = dataB 1 2 + ![1 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 1 4 = dataA 1 2 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 1 ⟨![1, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 1 (dataA 1 4) - B5 1 (dataA 1 4) (dataA 1 4 + ![1 / 10, -(1 / 6)]) = (-29 / 120 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 1 (dataA 1 2) ![1 / 5, 0] = (1 / 5 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 4 (τ + 1) * vth5 1 (dataA 1 4) (dataB 1 4) (τ + 1) = ∑ k, T5 4 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_4_0, T5_4_1, T5_4_2, T5_4_3, T5_4_4, T5_4_5]
  simp only [zero_mul, zero_add, add_zero]
  have hF := (f_triple hτ).1
  have hfT1 : LerchSums.eta ((τ + 1 + 1) / 2) = zeta 24 * LerchSums.eta (τ / 2) := by
    have := congrFun hF 1; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hfT2 : LerchSums.eta (2 * (τ + 1)) = zeta 12 * LerchSums.eta (2 * τ) := by
    have := congrFun hF 2; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  rw [show multPref 1 4 (τ + 1) = zeta 16 * LerchSums.eta (((τ + 1) + 1) / 2) / (2 * LerchSums.eta (τ + 1) ^ 2) from rfl]
  rw [hfT1, hη1]
  rw [show multPref 1 2 τ = zeta 60 ^ (-1 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have hc : zeta 16 * zeta 24 * cexp (2 * π * I * (((-29 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 5 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (-1 : ℤ) * zeta 60 ^ (-1 : ℤ) * cexp (π * I / 12) ^ 2 := by
    rw [u_zpow 240 240 239 (-1) (-1) (by push_cast; field_simp; ring), u_zpow 240 60 236 (-1) (-1) (by push_cast; field_simp; ring), u_zeta 240 16 15 (0) (by push_cast; field_simp; ring), u_zeta 240 24 10 (0) (by push_cast; field_simp; ring), u_e 240 182 ((-29 / 120 : ℝ)) (-1) (by push_cast; ring), u_e 240 48 ((1 / 5 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination ((1 : ℂ) * uN 240 ^ 255 + (-1 : ℂ) * uN 240 ^ 375) * u240_120
  calc _ = (zeta 16 * zeta 24 * cexp (2 * π * I * (((-29 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((1 / 5 : ℝ) : ℝ) : ℂ))) * LerchSums.eta (τ / 2) * vth5 1 (dataA 1 2) (dataB 1 2) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by field_simp; try ring
    _ = (zeta 240 ^ (-1 : ℤ) * zeta 60 ^ (-1 : ℤ) * cexp (π * I / 12) ^ 2) * LerchSums.eta (τ / 2) * vth5 1 (dataA 1 2) (dataB 1 2) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by rw [hc]
    _ = _ := by field_simp; try ring

set_option linter.style.longLine false in
private lemma Trow_1_5 {τ : ℂ} (hτ : 0 < τ.im) :
    H52 (τ + 1) 5 = (T5 *ᵥ H52 τ) 5 := by
  have hT := (T_rule.1 1 (dataA 1 5) (dataB 1 5) (dataA 1 5 + ![1 / 10, -(1 / 6)]) (T_rule.2.2 (dataA 1 5)) hτ).1
  have hv : vth5 1 (dataA 1 5) (dataB 1 5 + (dataA 1 5 + ![1 / 10, -(1 / 6)])) τ =
      cexp (2 * π * I * ((B5 1 (dataA 1 3) ![2 / 5, 0] : ℝ) : ℂ)) * vth5 1 (dataA 1 3) (dataB 1 3) τ := by
    rw [show dataB 1 5 + (dataA 1 5 + ![1 / 10, -(1 / 6)]) = dataB 1 3 + ![2 / 5, 0] from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    rw [show dataA 1 5 = dataA 1 3 from (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])]
    exact (b_shift 1 ⟨![2, 0], by rw [A5_mulVec]; exact (by ext l; fin_cases l <;> norm_num [dataA, dataB, discRep, detSecond])⟩ _ _ hτ).1
  rw [show Q5 1 (dataA 1 5) - B5 1 (dataA 1 5) (dataA 1 5 + ![1 / 10, -(1 / 6)]) = (-77 / 120 : ℝ) by rw [Q5_c, B5_c]; norm_num [dataA, detSecond]] at hT
  rw [show B5 1 (dataA 1 3) ![2 / 5, 0] = (4 / 5 : ℝ) by rw [B5_c]; norm_num [dataA, detSecond]] at hv
  have hη1 := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  show multPref 1 5 (τ + 1) * vth5 1 (dataA 1 5) (dataB 1 5) (τ + 1) = ∑ k, T5 5 k * (multPref 1 k τ * vth5 1 (dataA 1 k) (dataB 1 k) τ)
  rw [hT, hv, Fin.sum_univ_six, T5_5_0, T5_5_1, T5_5_2, T5_5_3, T5_5_4, T5_5_5]
  simp only [zero_mul, zero_add, add_zero]
  have hF := (f_triple hτ).1
  have hfT1 : LerchSums.eta ((τ + 1 + 1) / 2) = zeta 24 * LerchSums.eta (τ / 2) := by
    have := congrFun hF 1; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hfT2 : LerchSums.eta (2 * (τ + 1)) = zeta 12 * LerchSums.eta (2 * τ) := by
    have := congrFun hF 2; simpa [fTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  rw [show multPref 1 5 (τ + 1) = zeta 16 * LerchSums.eta (((τ + 1) + 1) / 2) / (2 * LerchSums.eta (τ + 1) ^ 2) from rfl]
  rw [hfT1, hη1]
  rw [show multPref 1 3 τ = zeta 60 ^ (-7 : ℤ) * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) from rfl]
  have hc : zeta 16 * zeta 24 * cexp (2 * π * I * (((-77 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((4 / 5 : ℝ) : ℝ) : ℂ)) = zeta 240 ^ (71 : ℤ) * zeta 60 ^ (-7 : ℤ) * cexp (π * I / 12) ^ 2 := by
    rw [u_zpow 240 240 71 (71) (0) (by push_cast; field_simp; ring), u_zpow 240 60 212 (-7) (-1) (by push_cast; field_simp; ring), u_zeta 240 16 15 (0) (by push_cast; field_simp; ring), u_zeta 240 24 10 (0) (by push_cast; field_simp; ring), u_e 240 86 ((-77 / 120 : ℝ)) (-1) (by push_cast; ring), u_e 240 192 ((4 / 5 : ℝ)) (0) (by push_cast; ring), u_cexp 240 10 (π * I / 12) 0 (by push_cast; ring)]
    linear_combination (0) * u240_120
  calc _ = (zeta 16 * zeta 24 * cexp (2 * π * I * (((-77 / 120 : ℝ) : ℝ) : ℂ)) * cexp (2 * π * I * (((4 / 5 : ℝ) : ℝ) : ℂ))) * LerchSums.eta (τ / 2) * vth5 1 (dataA 1 3) (dataB 1 3) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by field_simp; try ring
    _ = (zeta 240 ^ (71 : ℤ) * zeta 60 ^ (-7 : ℤ) * cexp (π * I / 12) ^ 2) * LerchSums.eta (τ / 2) * vth5 1 (dataA 1 3) (dataB 1 3) τ / (2 * cexp (π * I / 12) ^ 2 * LerchSums.eta τ ^ 2) := by rw [hc]
    _ = _ := by field_simp; try ring

private lemma norm_zeta5 (n : ℕ) : ‖zeta n‖ = 1 := by
  unfold MockTheta.SeventhOrder.zeta; rw [Complex.norm_exp]; simp [Complex.div_re]

private lemma norm_coef (c : ℂ) (h : ‖c‖ ≤ 1) (x : ℂ) {C : ℝ} (hx : ‖x‖ ≤ C) : ‖c * x‖ ≤ C := by
  rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg c]

private lemma bnd2 {c1 c2 x1 x2 : ℂ} {C1 C2 : ℝ} (h1 : ‖c1‖ ≤ 1) (h2 : ‖c2‖ ≤ 1)
    (b1 : ‖x1‖ ≤ C1) (b2 : ‖x2‖ ≤ C2) : ‖c1 * x1 + c2 * x2‖ ≤ C1 + C2 :=
  (norm_add_le _ _).trans (add_le_add (norm_coef c1 h1 x1 b1) (norm_coef c2 h2 x2 b2))

private lemma bnd4 {c1 c2 c3 c4 x1 x2 x3 x4 : ℂ} {C1 C2 C3 C4 : ℝ} (h1 : ‖c1‖ ≤ 1) (h2 : ‖c2‖ ≤ 1)
    (h3 : ‖c3‖ ≤ 1) (h4 : ‖c4‖ ≤ 1) (b1 : ‖x1‖ ≤ C1) (b2 : ‖x2‖ ≤ C2) (b3 : ‖x3‖ ≤ C3)
    (b4 : ‖x4‖ ≤ C4) :
    ‖1 * (c1 * x1 + c2 * x2) + 1 * (c3 * x3 + c4 * x4)‖ ≤ C1 + C2 + (C3 + C4) := by
  rw [one_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (bnd2 h1 h2 b1 b2) (bnd2 h3 h4 b3 b4))

private lemma R30_bdd {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    ∃ C : ℝ, ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), ‖Rab a b (30 * ((ξ : ℂ) + (v : ℂ) * I))‖ ≤ C := by
  obtain ⟨C, hC⟩ := LerchSums.Rab_bounded_at_cusp ha b (30 * ξ)
  refine ⟨C, ?_⟩
  have ht : Tendsto (fun v : ℝ => 30 * v) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun v : ℝ => 30 * v) (𝓝 0) (𝓝 (30 * 0)) := (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mul_pos (by norm_num : (0 : ℝ) < 30) hv
  filter_upwards [ht.eventually hC] with v hv
  have e : (30 : ℂ) * ((ξ : ℂ) + (v : ℂ) * I) = (((30 * ξ : ℚ) : ℂ) + ((30 * v : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [e]; exact hv

set_option linter.style.longLine false in
private lemma G51_bound (ξ : ℚ) :
    ∃ C : ℝ, ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin 6, ‖G51 ((ξ : ℂ) + (v : ℂ) * I) j‖ ≤ C := by
  obtain ⟨C1, h1⟩ := R30_bdd (a := 1 / 30) (by norm_num) (5 / 2) ξ
  obtain ⟨C2, h2⟩ := R30_bdd (a := 11 / 30) (by norm_num) (5 / 2) ξ
  obtain ⟨C3, h3⟩ := R30_bdd (a := 13 / 30) (by norm_num) (5 / 2) ξ
  obtain ⟨C4, h4⟩ := R30_bdd (a := 23 / 30) (by norm_num) (5 / 2) ξ
  obtain ⟨C5, h5⟩ := R30_bdd (a := 19 / 60) (by norm_num) (0) ξ
  obtain ⟨C6, h6⟩ := R30_bdd (a := 29 / 60) (by norm_num) (0) ξ
  obtain ⟨C7, h7⟩ := R30_bdd (a := 49 / 60) (by norm_num) (0) ξ
  obtain ⟨C8, h8⟩ := R30_bdd (a := 59 / 60) (by norm_num) (0) ξ
  obtain ⟨C9, h9⟩ := R30_bdd (a := 13 / 60) (by norm_num) (0) ξ
  obtain ⟨C10, h10⟩ := R30_bdd (a := 23 / 60) (by norm_num) (0) ξ
  obtain ⟨C11, h11⟩ := R30_bdd (a := 43 / 60) (by norm_num) (0) ξ
  obtain ⟨C12, h12⟩ := R30_bdd (a := 53 / 60) (by norm_num) (0) ξ
  obtain ⟨C13, h13⟩ := R30_bdd (a := 19 / 60) (by norm_num) (5 / 2) ξ
  obtain ⟨C14, h14⟩ := R30_bdd (a := 29 / 60) (by norm_num) (5 / 2) ξ
  obtain ⟨C15, h15⟩ := R30_bdd (a := 49 / 60) (by norm_num) (5 / 2) ξ
  obtain ⟨C16, h16⟩ := R30_bdd (a := 59 / 60) (by norm_num) (5 / 2) ξ
  obtain ⟨C17, h17⟩ := R30_bdd (a := 13 / 60) (by norm_num) (5 / 2) ξ
  obtain ⟨C18, h18⟩ := R30_bdd (a := 23 / 60) (by norm_num) (5 / 2) ξ
  obtain ⟨C19, h19⟩ := R30_bdd (a := 43 / 60) (by norm_num) (5 / 2) ξ
  obtain ⟨C20, h20⟩ := R30_bdd (a := 53 / 60) (by norm_num) (5 / 2) ξ
  refine ⟨|C1| + |C2| + |C3| + |C4| + |C5| + |C6| + |C7| + |C8| + |C9| + |C10| + |C11| + |C12| + |C13| + |C14| + |C15| + |C16| + |C17| + |C18| + |C19| + |C20|, ?_⟩
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] with v b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have hs : ∀ x : ℝ, x ≤ |x| := le_abs_self
  have ha := fun x : ℝ => abs_nonneg x
  intro j
  fin_cases j
  · show ‖G51 ((ξ : ℂ) + (v : ℂ) * I) 0‖ ≤ _
    rw [(G51_canon _).1]
    refine (bnd2 (norm_zeta5 _).le (by rw [norm_zpow, norm_zeta5, _root_.one_zpow]) b1 b2).trans ?_
    linarith [hs C1, hs C2, ha C1, ha C2, ha C3, ha C4, ha C5, ha C6, ha C7, ha C8, ha C9, ha C10, ha C11, ha C12, ha C13, ha C14, ha C15, ha C16, ha C17, ha C18, ha C19, ha C20]
  · show ‖G51 ((ξ : ℂ) + (v : ℂ) * I) 1‖ ≤ _
    rw [(G51_canon _).2.1]
    refine (bnd2 (norm_zeta5 _).le (by rw [norm_zpow, norm_zeta5, _root_.one_zpow]) b3 b4).trans ?_
    linarith [hs C3, hs C4, ha C1, ha C2, ha C3, ha C4, ha C5, ha C6, ha C7, ha C8, ha C9, ha C10, ha C11, ha C12, ha C13, ha C14, ha C15, ha C16, ha C17, ha C18, ha C19, ha C20]
  · show ‖G51 ((ξ : ℂ) + (v : ℂ) * I) 2‖ ≤ _
    rw [(G51_canon _).2.2.1]
    refine (bnd4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b5 b6 b7 b8).trans ?_
    linarith [hs C5, hs C6, hs C7, hs C8, ha C1, ha C2, ha C3, ha C4, ha C5, ha C6, ha C7, ha C8, ha C9, ha C10, ha C11, ha C12, ha C13, ha C14, ha C15, ha C16, ha C17, ha C18, ha C19, ha C20]
  · show ‖G51 ((ξ : ℂ) + (v : ℂ) * I) 3‖ ≤ _
    rw [(G51_canon _).2.2.2.1]
    refine (bnd4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b9 b10 b11 b12).trans ?_
    linarith [hs C9, hs C10, hs C11, hs C12, ha C1, ha C2, ha C3, ha C4, ha C5, ha C6, ha C7, ha C8, ha C9, ha C10, ha C11, ha C12, ha C13, ha C14, ha C15, ha C16, ha C17, ha C18, ha C19, ha C20]
  · show ‖G51 ((ξ : ℂ) + (v : ℂ) * I) 4‖ ≤ _
    rw [(G51_canon _).2.2.2.2.1]
    refine (bnd4 (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) b13 b14 b15 b16).trans ?_
    linarith [hs C13, hs C14, hs C15, hs C16, ha C1, ha C2, ha C3, ha C4, ha C5, ha C6, ha C7, ha C8, ha C9, ha C10, ha C11, ha C12, ha C13, ha C14, ha C15, ha C16, ha C17, ha C18, ha C19, ha C20]
  · show ‖G51 ((ξ : ℂ) + (v : ℂ) * I) 5‖ ≤ _
    rw [(G51_canon _).2.2.2.2.2]
    refine (bnd4 (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) (by rw [norm_mul]; simp [norm_zpow, norm_zeta5]; norm_num) b17 b18 b19 b20).trans ?_
    linarith [hs C17, hs C18, hs C19, hs C20, ha C1, ha C2, ha C3, ha C4, ha C5, ha C6, ha C7, ha C8, ha C9, ha C10, ha C11, ha C12, ha C13, ha C14, ha C15, ha C16, ha C17, ha C18, ha C19, ha C20]


end CasimirAux5

/-! ### Row 6.7.8: Zwegers Proposition 4.10 (`p5:prop:410`) -/

/-- **Proposition 6.7.8** (`p5:prop:410`, Zwegers Prop. 4.10).
`F_{5, 1} = H_{5, 1} + G_{5, 1}`, `H_{5, 1}` is `C^∞` on `ℍ` (real-analyticity is not claimed),
satisfies the weight-`1/2` `T`- and `S`-laws with `T₅` and `(2/√5) M₅`, is an eigenfunction of
`Ω_{1/2}` with eigenvalue `3/16`, and `G_{5, 1}` is bounded as `τ ↓ ξ` for every `ξ ∈ ℚ`. -/
theorem prop410 :
    (∀ τ : ℂ, 0 < τ.im → F51 τ = H51 τ + G51 τ) ∧
    (∀ j : Fin 6, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ H51 τ j) {τ : ℂ | 0 < τ.im}) ∧
    (∀ τ : ℂ, 0 < τ.im → H51 (τ + 1) = T5 *ᵥ H51 τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      H51 (-1 / τ) = sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H51 τ))) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 6,
      casimirHalf (fun w ↦ H51 w j) τ = (3 / 16 : ℂ) * H51 τ j) ∧
    (∀ ξ : ℚ, ∃ C : ℝ, ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin 6,
      ‖G51 ((ξ : ℂ) + (v : ℂ) * I) j‖ ≤ C) := by
  have hE : ∀ j, Eig5 (fun w ↦ H51 w j) := fun j => by simpa using H5_eig 0 j
  refine ⟨fun τ hτ => F51_eq hτ, fun j => (hE j).1, fun τ hτ => ?_,
    fun τ hτ => (S_ledger hτ).2.2.2.1, fun τ hτ j => (hE j).2 τ hτ, G51_bound⟩
  funext j
  fin_cases j
  · exact Trow_0_0 hτ
  · exact Trow_0_1 hτ
  · exact Trow_0_2 hτ
  · exact Trow_0_3 hτ
  · exact Trow_0_4 hτ
  · exact Trow_0_5 hτ

/-! ### Row 6.7.9: Zwegers Proposition 4.13 (`p5:prop:413`) -/

/-- **Proposition 6.7.9** (`p5:prop:413`, Zwegers Prop. 4.13).
`F_{5, 2} = H_{5, 2} + G_{5, 2}`, `H_{5, 2}` is `C^∞` on `ℍ` (real-analyticity is not claimed),
satisfies the same weight-`1/2` `T`- and `S`-laws with `T₅` and `(2/√5) M₅`, is an eigenfunction
of `Ω_{1/2}` with eigenvalue `3/16`, and `G_{5, 2}` is bounded as `τ ↓ ξ` for every `ξ ∈ ℚ`. -/
theorem prop413 :
    (∀ τ : ℂ, 0 < τ.im → F52 τ = H52 τ + G52 τ) ∧
    (∀ j : Fin 6, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ H52 τ j) {τ : ℂ | 0 < τ.im}) ∧
    (∀ τ : ℂ, 0 < τ.im → H52 (τ + 1) = T5 *ᵥ H52 τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      H52 (-1 / τ) = sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ H52 τ))) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 6,
      casimirHalf (fun w ↦ H52 w j) τ = (3 / 16 : ℂ) * H52 τ j) ∧
    (∀ ξ : ℚ, ∃ C : ℝ, ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin 6,
      ‖G52 ((ξ : ℂ) + (v : ℂ) * I) j‖ ≤ C) := by
  have hE : ∀ j, Eig5 (fun w ↦ H52 w j) := fun j => by simpa using H5_eig 1 j
  refine ⟨fun τ hτ => F52_eq hτ, fun j => (hE j).1, fun τ hτ => ?_,
    fun τ hτ => (S_ledger hτ).2.2.2.2, fun τ hτ j => (hE j).2 τ hτ, fun ξ => ?_⟩
  · funext j
    fin_cases j
    · exact Trow_1_0 hτ
    · exact Trow_1_1 hτ
    · exact Trow_1_2 hτ
    · exact Trow_1_3 hτ
    · exact Trow_1_4 hτ
    · exact Trow_1_5 hτ
  · obtain ⟨C, hC⟩ := G51_bound ξ
    exact ⟨C, hC.mono fun v hv j => by simpa [G52, norm_neg] using hv j⟩

end MockTheta.FifthOrder.Fifth
