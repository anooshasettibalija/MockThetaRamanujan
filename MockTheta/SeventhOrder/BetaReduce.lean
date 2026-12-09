import Mathlib
import MockTheta.LerchSums.Rab
import MockTheta.IndefiniteTheta.Defs
import MockTheta.IndefiniteTheta.Convergence

/-!
# Reduction of the `β`-part (Zwegers 4.3)

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.5 Reduction of the `β`-part (Zwegers 4.3).

Zwegers' Proposition 4.3: for an indefinite form of type `(r - 1, 1)` and a primitive integer vector
`c` in the cone, the `β`-part of the indefinite theta function is a finite linear combination of
functions `R_{a, b}` times positive-definite theta series of rank `r - 1`.

## Main declarations
* `MockTheta.SeventhOrder.betaSum_reduce` — Proposition `p4:prop:z43` (Zwegers Prop. 4.3).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.5.1`, `6.5.1`.

Row 6.5.1 (`p5:prop:z43-five`) is the same statement; it uses `betaSum_reduce`, which is
imported by `MockTheta.FifthOrder.BetaReduce`.
-/

namespace MockTheta.SeventhOrder

open Complex Real
open MockTheta.LerchSums (betaFn Rab)
open MockTheta.IndefiniteTheta (IndefForm IsPrimitive coneCQ)

section BetaReduceAux

open Matrix MockTheta.IndefiniteTheta

variable {r : ℕ}

private lemma B_add_left' (F : IndefForm r) (x y z : Fin r → ℝ) :
    F.B (x + y) z = F.B x z + F.B y z := by
  simp [IndefForm.B, bilinForm, add_dotProduct]
private lemma B_add_right' (F : IndefForm r) (x y z : Fin r → ℝ) :
    F.B x (y + z) = F.B x y + F.B x z := by
  simp [IndefForm.B, bilinForm, mulVec_add, dotProduct_add]
private lemma B_smul_left' (F : IndefForm r) (t : ℝ) (x z : Fin r → ℝ) :
    F.B (t • x) z = t * F.B x z := by
  simp [IndefForm.B, bilinForm, smul_dotProduct]
private lemma B_smul_right' (F : IndefForm r) (t : ℝ) (x z : Fin r → ℝ) :
    F.B x (t • z) = t * F.B x z := by
  simp [IndefForm.B, bilinForm, mulVec_smul, dotProduct_smul]
private lemma B_sub_left' (F : IndefForm r) (x y z : Fin r → ℝ) :
    F.B (x - y) z = F.B x z - F.B y z := by
  simp [IndefForm.B, bilinForm, sub_dotProduct]
private lemma B_sub_right' (F : IndefForm r) (x y z : Fin r → ℝ) :
    F.B x (y - z) = F.B x y - F.B x z := by
  simp [IndefForm.B, bilinForm, mulVec_sub, dotProduct_sub]
private lemma B_comm' (F : IndefForm r) (x y : Fin r → ℝ) : F.B x y = F.B y x := by
  have hs : (F.A.map (Int.cast : ℤ → ℝ))ᵀ = F.A.map (Int.cast : ℤ → ℝ) := by
    rw [← transpose_map, F.isSymm.eq]
  simp only [IndefForm.B, bilinForm]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
private lemma B_self' (F : IndefForm r) (x : Fin r → ℝ) : F.B x x = 2 * F.Q x := by
  simp only [IndefForm.B, IndefForm.Q, quadForm, bilinForm]; ring
private lemma Q_add' (F : IndefForm r) (x y : Fin r → ℝ) :
    F.Q (x + y) = F.Q x + F.Q y + F.B x y := by
  have h := B_self' F (x + y)
  rw [B_add_left', B_add_right', B_add_right', B_self', B_self', B_comm' F y x] at h
  linarith
private lemma Q_smul' (F : IndefForm r) (t : ℝ) (x : Fin r → ℝ) : F.Q (t • x) = t ^ 2 * F.Q x := by
  have h := B_self' F (t • x)
  rw [B_smul_left', B_smul_right', B_self'] at h
  linarith

private lemma continuous_Q' (F : IndefForm r) : Continuous fun x ↦ F.Q x := by
  change Continuous fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x)
  fun_prop

private lemma continuous_B' (F : IndefForm r) (c : Fin r → ℝ) : Continuous fun x ↦ F.B c x := by
  change Continuous fun x ↦ c ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x
  fun_prop

/-- `Q_c` is coercive: `Q_c(v) ≥ κ ‖v‖²`. -/
private lemma Qc_coercive (F : IndefForm r) {c : Fin r → ℝ} (hq : F.Q c < 0) :
    ∃ κ > 0, ∀ v, κ * ‖v‖ ^ 2 ≤ quadFormQc F.A c v := by
  set f : (Fin r → ℝ) → ℝ := fun v ↦ quadFormQc F.A c v with hf
  have hcont : Continuous f := by
    change Continuous fun ν ↦ F.Q ν - F.B c ν ^ 2 / (2 * F.Q c)
    exact (continuous_Q' F).sub (((continuous_B' F c).pow 2).div_const _)
  have hhom : ∀ (t : ℝ) v, f (t • v) = t ^ 2 * f v := fun t v ↦ by
    change F.Q (t • v) - F.B c (t • v) ^ 2 / (2 * F.Q c) =
      t ^ 2 * (F.Q v - F.B c v ^ 2 / (2 * F.Q c))
    rw [Q_smul', B_smul_right']; ring
  have hcc : c ∈ coneCQ F.A c := ⟨hq, by change F.B c c < 0; rw [B_self']; linarith⟩
  have hpos : ∀ v, v ≠ 0 → 0 < f v := fun v hv ↦ Qc_posdef F hq hcc hv
  have hf0 : f 0 = 0 := by have := hhom 0 0; simpa using this
  set S := Metric.sphere (0 : Fin r → ℝ) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun w ↦ ?_⟩
    by_cases hw0 : w = 0
    · have : f 0 = 0 := hf0
      rw [hw0, norm_zero]; simp only [hf] at this; rw [this]; simp
    · exfalso
      have : ‖w‖⁻¹ • w ∈ S := by simp [S, norm_smul, hw0]
      rw [he] at this; exact this
  obtain ⟨w₀, hw₀S, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hw₀0 : w₀ ≠ 0 := by
    intro h; have := hw₀S; simp [S, h] at this
  refine ⟨f w₀, hpos w₀ hw₀0, fun w ↦ ?_⟩
  by_cases hw0 : w = 0
  · have : f 0 = 0 := hf0
    rw [hw0, norm_zero]; simp only [hf] at this; rw [this]; simp
  · have hmem : ‖w‖⁻¹ • w ∈ S := by simp [S, norm_smul, hw0]
    have h1 := hmin hmem
    simp only [Set.mem_ofPred_eq] at h1
    rw [hhom] at h1
    have e : f w = ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * f w) := by field_simp
    change f w₀ * ‖w‖ ^ 2 ≤ f w
    rw [e]
    nlinarith [sq_nonneg ‖w‖, mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)]

/-- Summability of `n ↦ exp(-2π y κ ‖a + n‖²)` over a set `S` of lattice points. -/
private lemma summable_gauss_lattice (a : Fin r → ℝ) (S : Set (Fin r → ℤ)) {s : ℝ} (hs : 0 < s) :
    Summable (fun n : S ↦ Real.exp (-(s * ‖a + fun i ↦ ((n : Fin r → ℤ) i : ℝ)‖ ^ 2))) := by
  have h := (lattice_sum_exp_linear a S (fun v ↦ s * ‖v‖ ^ 2) (m := 1) (C := 1 / (4 * s))
    one_pos (by positivity) fun n _ ↦ by
      have : 0 ≤ s * (‖a + fun i ↦ (n i : ℝ)‖ - 1 / (2 * s)) ^ 2 := by positivity
      have e : s * (‖a + fun i ↦ (n i : ℝ)‖ - 1 / (2 * s)) ^ 2 =
          s * ‖a + fun i ↦ (n i : ℝ)‖ ^ 2 - ‖a + fun i ↦ (n i : ℝ)‖ + 1 / (4 * s) := by
        field_simp; ring
      linarith).2.1
  exact h


private lemma sign_mul_neg {t : ℝ} (ht : t < 0) (x : ℝ) : Real.sign (x * t) = -Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg h ht), Real.sign_of_neg h]; norm_num
  · simp [h]
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg h ht), Real.sign_of_pos h]

/-- The norm of the `ν`-th term is at most `exp(-2π Q_c(ν) y)`. -/
private lemma term_norm_le (F : IndefForm r) {c : Fin r → ℝ} (hq : F.Q c < 0) (b ν : Fin r → ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    ‖((Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im) : ℝ) : ℂ) *
        cexp (2 * π * I * (F.Q ν : ℂ) * τ + 2 * π * I * (F.B ν b : ℂ))‖ ≤
      Real.exp (-2 * π * quadFormQc F.A c ν * τ.im) := by
  have hcc : c ∈ coneCQ F.A c := ⟨hq, by change F.B c c < 0; rw [B_self']; linarith⟩
  have h := (indefWeight_bound F hq hcc hcc).1 c (by simp) ν τ hτ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  convert h using 2
  simp [Complex.mul_re]

end BetaReduceAux

/-! ### Row 5.5.1: Reduction of the `β`-part (`p4:prop:z43`, Zwegers Prop. 4.3) -/

/-- **Proposition 5.5.1** (`p4:prop:z43`, Zwegers Prop. 4.3). For an indefinite form `F` of
type `(r - 1, 1)`, a primitive integer vector `c ∈ C_Q ∩ ℤ^r`, characteristics `a, b ∈ ℝ^r`,
a finite set `P₀ ⊂ a + ℤ^r` of representatives for the strip `0 ≤ B(c, μ) / (2 Q(c)) < 1`
modulo `⟨c⟩^⊥_ℤ`, and `τ ∈ ℍ`, the `β`-sum factors as a finite sum over `μ₀ ∈ P₀` of
`-R_{B(c, μ₀)/(2 Q(c)), -B(c, b)}(-2 Q(c) τ)` times the inner positive-definite theta series. -/
theorem betaSum_reduce {r : ℕ} (F : IndefForm r) (c₀ : Fin r → ℝ)
    (cZ : Fin r → ℤ) (hcPrim : IsPrimitive cZ)
    (hc : (fun i ↦ (cZ i : ℝ)) ∈ coneCQ F.A c₀)
    (a b : Fin r → ℝ) (P₀ : Finset (Fin r → ℝ))
    (hP₀_mem : ∀ μ₀ ∈ P₀,
      (∃ n : Fin r → ℤ, μ₀ = a + fun i ↦ (n i : ℝ)) ∧
      0 ≤ F.B (fun i ↦ (cZ i : ℝ)) μ₀ / (2 * F.Q (fun i ↦ (cZ i : ℝ))) ∧
      F.B (fun i ↦ (cZ i : ℝ)) μ₀ / (2 * F.Q (fun i ↦ (cZ i : ℝ))) < 1)
    (hP₀_rep : ∀ n : Fin r → ℤ,
      let c : Fin r → ℝ := fun i ↦ (cZ i : ℝ)
      let μ : Fin r → ℝ := a + fun i ↦ (n i : ℝ)
      0 ≤ F.B c μ / (2 * F.Q c) → F.B c μ / (2 * F.Q c) < 1 →
      ∃! p : {μ₀ // μ₀ ∈ P₀} × {ξ : Fin r → ℤ // F.B c (fun i ↦ (ξ i : ℝ)) = 0},
        μ = p.1.1 + fun i ↦ (p.2.1 i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    let c : Fin r → ℝ := fun i ↦ (cZ i : ℝ)
    (∑' n : Fin r → ℤ,
      let ν : Fin r → ℝ := a + fun i ↦ (n i : ℝ)
      ((Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im) : ℝ) : ℂ) *
        cexp (2 * π * I * (F.Q ν : ℂ) * τ + 2 * π * I * (F.B ν b : ℂ))) =
    -∑ μ₀ ∈ P₀,
      Rab (F.B c μ₀ / (2 * F.Q c)) (-F.B c b) (-2 * (F.Q c : ℂ) * τ) *
        ∑' ξ : {ξ : Fin r → ℤ // F.B c (fun i ↦ (ξ i : ℝ)) = 0},
          let μ₀Perp : Fin r → ℝ := μ₀ - (F.B c μ₀ / (2 * F.Q c)) • c
          let bPerp : Fin r → ℝ := b - (F.B c b / (2 * F.Q c)) • c
          let α : Fin r → ℝ := μ₀Perp + fun i ↦ (ξ.1 i : ℝ)
          cexp (2 * π * I * (F.Q α : ℂ) * τ + 2 * π * I * (F.B α bPerp : ℂ)) := by
  intro c
  have hq : F.Q c < 0 := hc.1
  have hq0 : F.Q c ≠ 0 := hq.ne
  set q := F.Q c with hqdef
  have hBcc : F.B c c = 2 * q := B_self' F c
  set κf : (Fin r → ℝ) → ℝ := fun μ ↦ F.B c μ / (2 * q) with hκf
  have hκ_add : ∀ (μ : Fin r → ℝ) (ξ : Fin r → ℤ) (m : ℤ), F.B c (fun i ↦ (ξ i : ℝ)) = 0 →
      κf (μ + (fun i ↦ (ξ i : ℝ)) + (m : ℝ) • c) = κf μ + m := by
    intro μ ξ m hξ
    simp only [hκf, B_add_right', B_smul_right', hξ, hBcc]
    field_simp; ring
  set P := {μ₀ // μ₀ ∈ P₀}
  set Sp := {ξ : Fin r → ℤ // F.B c (fun i ↦ (ξ i : ℝ)) = 0}
  choose n0 hn0 using fun μ₀ : P ↦ (hP₀_mem μ₀.1 μ₀.2).1
  have hstrip : ∀ μ₀ : P, 0 ≤ κf μ₀.1 ∧ κf μ₀.1 < 1 := fun μ₀ ↦ (hP₀_mem μ₀.1 μ₀.2).2
  let e : P × (ℤ × Sp) → (Fin r → ℤ) := fun x ↦ n0 x.1 + x.2.2.1 + x.2.1 • cZ
  have he : ∀ x : P × (ℤ × Sp), a + (fun i ↦ ((e x) i : ℝ)) =
      x.1.1 + (fun i ↦ (x.2.2.1 i : ℝ)) + (x.2.1 : ℝ) • c := by
    intro x; rw [hn0 x.1]; ext i; simp [e, c]; ring
  have hfloor : ∀ (μ₀ : P) (m : ℤ), ⌊κf μ₀.1 + m⌋ = m := fun μ₀ m ↦ by
    rw [Int.floor_eq_iff]; constructor <;> linarith [hstrip μ₀]
  have hcast_inj : ∀ n n' : Fin r → ℤ,
      (a + fun i ↦ (n i : ℝ)) = (a + fun i ↦ (n' i : ℝ)) → n = n' :=
    fun n n' h ↦ by
      ext i; have := congrFun h i; simp at this; exact_mod_cast this
  have hbij : Function.Bijective e := by
    constructor
    · rintro ⟨μ₀, m, ξ⟩ ⟨μ₀', m', ξ'⟩ hx
      have h1 := he ⟨μ₀, m, ξ⟩
      have h2 := he ⟨μ₀', m', ξ'⟩
      rw [hx] at h1; rw [h1] at h2
      simp only at h2
      have hk := congrArg κf h2
      rw [hκ_add _ _ _ ξ.2, hκ_add _ _ _ ξ'.2] at hk
      have hm : m = m' := by rw [← hfloor μ₀ m, ← hfloor μ₀' m', hk]
      subst hm
      have h3 : μ₀.1 + (fun i ↦ (ξ.1 i : ℝ)) = μ₀'.1 + (fun i ↦ (ξ'.1 i : ℝ)) := by
        have := congrArg (fun v ↦ v - (m : ℝ) • c) h2; simpa using this
      have hrep := hP₀_rep (n0 μ₀ + ξ.1)
      simp only at hrep
      have hμ : (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) = μ₀.1 + fun i ↦ (ξ.1 i : ℝ) := by
        rw [hn0 μ₀]; ext i; simp; ring
      have hκμ : κf (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) = κf μ₀.1 := by
        rw [hμ]; have := hκ_add μ₀.1 ξ.1 0 ξ.2; simpa using this
      have hlo : 0 ≤ κf (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) := by rw [hκμ]; exact (hstrip μ₀).1
      have hhi : κf (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) < 1 := by rw [hκμ]; exact (hstrip μ₀).2
      obtain ⟨p, -, huniq⟩ := hrep hlo hhi
      have e1 := huniq (μ₀, ξ) hμ
      have e2 := huniq (μ₀', ξ') (hμ.trans h3)
      have := e1.trans e2.symm
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · intro n
      set m := ⌊κf (a + fun i ↦ (n i : ℝ))⌋ with hm
      have hrep := hP₀_rep (n - m • cZ)
      simp only at hrep
      have hμ : (a + fun i ↦ ((n - m • cZ) i : ℝ)) = (a + fun i ↦ (n i : ℝ)) - (m : ℝ) • c := by
        ext i; simp [c]; ring
      have hκμ : κf (a + fun i ↦ ((n - m • cZ) i : ℝ)) = κf (a + fun i ↦ (n i : ℝ)) - m := by
        rw [hμ]; simp only [hκf, B_sub_right', B_smul_right', hBcc]; field_simp
      have hlo : 0 ≤ κf (a + fun i ↦ ((n - m • cZ) i : ℝ)) := by
        rw [hκμ]; linarith [Int.floor_le (κf (a + fun i ↦ (n i : ℝ)))]
      have hhi : κf (a + fun i ↦ ((n - m • cZ) i : ℝ)) < 1 := by
        rw [hκμ]; linarith [Int.lt_floor_add_one (κf (a + fun i ↦ (n i : ℝ)))]
      obtain ⟨⟨μ₀, ξ⟩, hp, -⟩ := hrep hlo hhi
      refine ⟨⟨μ₀, m, ξ⟩, hcast_inj _ _ ?_⟩
      rw [he]; simp only
      rw [← hp, hμ]; abel
  set y := τ.im with hy
  set σ : ℂ := -2 * (q : ℂ) * τ with hσ
  have hσim : σ.im = -2 * q * y := by simp [hσ, hy]
  have hσpos : 0 < σ.im := by rw [hσim]; nlinarith
  set bP : Fin r → ℝ := b - (F.B c b / (2 * q)) • c with hbP
  let θ : P → Sp → ℂ := fun μ₀ ξ ↦
    cexp (2 * π * I * (F.Q (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) : ℂ) * τ +
      2 * π * I * (F.B (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) bP : ℂ))
  let T : (Fin r → ℝ) → ℂ := fun ν ↦
    ((Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / q) * y) : ℝ) : ℂ) *
      cexp (2 * π * I * (F.Q ν : ℂ) * τ + 2 * π * I * (F.B ν b : ℂ))
  have hperp : ∀ (μ₀ : P) (ξ : Sp), F.B c (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) = 0 := by
    intro μ₀ ξ
    rw [B_add_right', B_sub_right', B_smul_right', hBcc, ξ.2]
    simp only [hκf]; field_simp; ring
  have hfac : ∀ x : P × (ℤ × Sp), T (a + fun i ↦ ((e x) i : ℝ)) =
      -(LerchSums.RabTerm (κf x.1.1) (-F.B c b) x.2.1 σ * θ x.1 x.2.2) := by
    rintro ⟨μ₀, m, ξ⟩
    set κ₀ := κf μ₀.1
    set α : Fin r → ℝ := μ₀.1 - κ₀ • c + fun i ↦ (ξ.1 i : ℝ) with hα
    set lam : ℝ := (m : ℝ) + κ₀ with hlam
    have hν : a + (fun i ↦ ((e (μ₀, m, ξ)) i : ℝ)) = lam • c + α := by
      rw [he]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hα,
        hlam]; ring
    have hBα : F.B c α = 0 := hperp μ₀ ξ
    have hBν : F.B c (lam • c + α) = lam * (2 * q) := by
      rw [B_add_right', B_smul_right', hBcc, hBα, add_zero]
    have hQν : F.Q (lam • c + α) = lam ^ 2 * q + F.Q α := by
      rw [Q_add', Q_smul', B_smul_left', hBα, mul_zero, add_zero]
    have hBνb : F.B (lam • c + α) b = lam * F.B c b + F.B α bP := by
      rw [B_add_left', B_smul_left', hbP, B_sub_right', B_smul_right', B_comm' F α c, hBα]
      ring
    have hsign : Real.sign (lam * (2 * q)) = -Real.sign lam := sign_mul_neg (by linarith) lam
    have hβ : -((lam * (2 * q)) ^ 2 / q) * y = 2 * ((m : ℝ) + κ₀) ^ 2 * σ.im := by
      rw [hσim, hlam]; field_simp
    show T (a + fun i ↦ ((e (μ₀, m, ξ)) i : ℝ)) = _
    simp only [T]
    rw [hν, hBν, hQν, hBνb, hsign, hβ]
    unfold LerchSums.RabTerm
    simp only [θ]
    rw [← hα, ← hlam]
    have hexp : cexp (2 * π * I * ((lam ^ 2 * q + F.Q α : ℝ) : ℂ) * τ +
        2 * π * I * ((lam * F.B c b + F.B α bP : ℝ) : ℂ)) =
        cexp (-π * I * ((lam : ℝ) : ℂ) ^ 2 * σ -
            2 * π * I * ((lam : ℝ) : ℂ) * ((-F.B c b : ℝ) : ℂ)) *
          cexp (2 * π * I * (F.Q α : ℂ) * τ + 2 * π * I * (F.B α bP : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [hσ]; push_cast; ring
    rw [hexp]; push_cast; ring
  obtain ⟨κ, hκ, hcoer⟩ := Qc_coercive F hq
  have hs : 0 < 2 * π * κ * y := by positivity
  have hTsum : Summable (fun n : Fin r → ℤ ↦ ‖T (a + fun i ↦ (n i : ℝ))‖) := by
    have hg := summable_gauss_lattice a Set.univ hs
    have hg' : Summable (fun n : Fin r → ℤ ↦
        Real.exp (-(2 * π * κ * y * ‖a + fun i ↦ (n i : ℝ)‖ ^ 2))) :=
      (Equiv.Set.univ (Fin r → ℤ)).symm.summable_iff.2 hg
    refine hg'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine (term_norm_le F hq b _ hτ).trans (Real.exp_le_exp.2 ?_)
    have := hcoer (a + fun i ↦ (n i : ℝ))
    have hy0 : 0 < y := hτ
    nlinarith [Real.pi_pos]
  have hθsum : ∀ μ₀ : P, Summable (fun ξ : Sp ↦ ‖θ μ₀ ξ‖) := by
    intro μ₀
    have hg := summable_gauss_lattice (μ₀.1 - κf μ₀.1 • c)
      {ξ : Fin r → ℤ | F.B c (fun i ↦ (ξ i : ℝ)) = 0} hs
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_) hg
    simp only [θ]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have hQ := MockTheta.IndefiniteTheta.Qc_eq_on_perp F.A c _ (hperp μ₀ ξ)
    have := hcoer (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ))
    rw [hQ] at this
    have hre : (2 * π * I * (F.Q (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) : ℂ) * τ +
        2 * π * I * (F.B (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) bP : ℂ)).re =
        -2 * π * F.Q (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) * y := by
      simp [Complex.mul_re, hy]
    rw [hre]
    have hy0 : 0 < y := hτ
    change _ ≤ -(2 * π * κ * y * ‖μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)‖ ^ 2)
    change κ * _ ≤ F.Q _ at this
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hy0).le (sub_nonneg.2 this)]
  have hRsum : ∀ μ₀ : P, Summable (fun m : ℤ ↦ ‖LerchSums.RabTerm (κf μ₀.1) (-F.B c b) m σ‖) :=
    fun μ₀ ↦ LerchSums.Rab_summable _ _ hσpos
  let E := Equiv.ofBijective e hbij
  have hfs : Summable (fun x : P × (ℤ × Sp) ↦ T (a + fun i ↦ ((e x) i : ℝ))) :=
    (E.summable_iff (f := fun n : Fin r → ℤ ↦ T (a + fun i ↦ (n i : ℝ)))).2 hTsum.of_norm
  show ∑' n : Fin r → ℤ, T (a + fun i ↦ (n i : ℝ)) = _
  rw [← E.tsum_eq (fun n : Fin r → ℤ ↦ T (a + fun i ↦ (n i : ℝ)))]
  change ∑' x : P × (ℤ × Sp), T (a + fun i ↦ ((e x) i : ℝ)) = _
  rw [hfs.tsum_prod, tsum_fintype]
  have hinner : ∀ μ₀ : P, ∑' p : ℤ × Sp, T (a + fun i ↦ ((e (μ₀, p)) i : ℝ)) =
      -(Rab (κf μ₀.1) (-F.B c b) σ * ∑' ξ : Sp, θ μ₀ ξ) := by
    intro μ₀
    simp only [hfac]
    rw [tsum_neg, LerchSums.Rab, tsum_mul_tsum_of_summable_norm (hRsum μ₀) (hθsum μ₀)]
  simp only [hinner]
  rw [Finset.sum_neg_distrib, Finset.sum_coe_sort P₀
    (fun μ₀ ↦ Rab (κf μ₀) (-F.B c b) σ * ∑' ξ : Sp,
      cexp (2 * π * I * (F.Q (μ₀ - κf μ₀ • c + fun i ↦ (ξ.1 i : ℝ)) : ℂ) * τ +
        2 * π * I * (F.B (μ₀ - κf μ₀ • c + fun i ↦ (ξ.1 i : ℝ)) bP : ℂ)))]

end MockTheta.SeventhOrder
