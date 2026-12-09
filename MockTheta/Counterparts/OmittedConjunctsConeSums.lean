import MockTheta.FifthOrder.Basic
import MockTheta.MockThetaConjectures.Basic
import MockTheta.FifthOrderVector.Basic

/-!
# Omitted conjuncts: cone sums, a Jacobi symbol generator clause, Laurent expansions at radius `∞`

Counterparts for Chapters 6, 10 and 11 of the TeX.

Corollaries of existing theorems that state clauses of the TeX not exposed by the row statements:
the eight cone sums of row 6.3.1, the generator clause of row 11.6.1(a), and row 10.3.1(a), (c)
with outer radius `∞`.

## Main declarations
* `MockTheta.FifthOrder.Fifth.cone_summable_eight` — row 6.3.1, last sentence: the eight cone sums converge absolutely.
* `MockTheta.FifthOrderVector.Theta.jacobiSym_generator` — row 11.6.1(a), last clause: `(g/p) = -1` for a generator `g`.
* `MockTheta.MockThetaConjectures.Hickerson.laurent_expansion_unbounded` — row 10.3.1(a), (c) for `r₂ = ∞`.

## Numbered statements
None; this file adds corollaries of rows declared elsewhere. No existing declaration is changed.
-/

open Complex

namespace MockTheta.FifthOrder.Fifth

/-- **Row 6.3.1, last sentence.** The eight exponents `(α, β, γ, δ)` of the row satisfy the
hypotheses, so the eight cone sums converge absolutely. -/
theorem cone_summable_eight {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    ∀ e ∈ ([(5 / 2, 1 / 2, 1, 0), (5 / 2, 3 / 2, 1, 0), (5, 2, 2, 1), (5, 4, 2, 1),
        (5 / 2, 1 / 2, 3 / 2, 1 / 2), (5 / 2, 3 / 2, 3 / 2, 1 / 2), (5, 2, 3, 1),
        (5, 4, 3, 1)] : List (ℝ × ℝ × ℝ × ℝ)),
      Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦
        ‖q‖ ^ (e.1 * (p.1.1 : ℝ) ^ 2 + e.2.1 * (p.1.1 : ℝ) - e.2.2.1 * (p.1.2 : ℝ) ^ 2 -
          e.2.2.2 * (p.1.2 : ℝ))) := by
  intro e he
  have h : 0 ≤ e.2.2.1 ∧ 1 ≤ e.1 - e.2.2.1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact cone_summable h.1 h.2 hq0 hq1

end MockTheta.FifthOrder.Fifth

namespace MockTheta.FifthOrderVector.Theta

/-- **Row 11.6.1(a), last clause.** `(g/p) = -1` for a generator `g` of `(ℤ/pℤ)ˣ`, `p` odd. -/
theorem jacobiSym_generator {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g : ℤ} (u : (ZMod p)ˣ)
    (hu : (u : ZMod p) = (g : ZMod p)) (hgen : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers u) :
    jacobiSym g p = -1 := by
  have hp : p.Prime := Fact.out
  have hg0 : (g : ZMod p) ≠ 0 := by rw [← hu]; exact u.ne_zero
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases legendreSym.eq_one_or_neg_one p hg0 with h | h
  · exfalso
    obtain ⟨y, hy⟩ := (legendreSym.eq_one_iff p hg0).mp h
    have hy0 : y ≠ 0 := fun h0 ↦ hg0 (by rw [hy, h0, zero_mul])
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen (Units.mk0 y hy0))
    have hsq : u = (u ^ k) ^ 2 := by
      rw [hk]; ext; rw [hu, hy]; simp [sq]
    have ho : orderOf u = p - 1 := by
      rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hgen
    have h1 : u ^ (2 * k - 1) = 1 := by
      rw [zpow_sub, zpow_one, mul_comm 2 k, zpow_mul, zpow_ofNat, ← hsq, mul_inv_cancel]
    have hd : ((orderOf u : ℕ) : ℤ) ∣ 2 * k - 1 := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [ho] at hd
    have hodd := hp.eq_two_or_odd'.resolve_left hp2
    obtain ⟨b, hb⟩ := hodd
    have h2 : (2 : ℤ) ∣ 2 * k - 1 := by
      refine dvd_trans ⟨b, ?_⟩ hd
      rw [hb]; push_cast; simp
    omega
  · exact h

end MockTheta.FifthOrderVector.Theta

namespace MockTheta.MockThetaConjectures.Hickerson

/-- **Row 10.3.1(a), (c) for `r₂ = ∞`.** For `G` holomorphic on `{|z| > r₁}`: the Laurent
coefficients do not depend on the radius, and the Laurent series converges absolutely to `G`. -/
theorem laurent_expansion_unbounded {r₁ : ℝ} {G : ℂ → ℂ} (hr : 0 ≤ r₁)
    (hG : DifferentiableOn ℂ G {z : ℂ | r₁ < ‖z‖}) :
    (∀ (r : ℤ) {ρ₁ ρ₂ : ℝ}, r₁ < ρ₁ → r₁ < ρ₂ → laurentCoeff G r ρ₁ = laurentCoeff G r ρ₂) ∧
    (∀ {ρ : ℝ}, r₁ < ρ → ∀ z : ℂ, r₁ < ‖z‖ →
      Summable (fun r : ℤ ↦ ‖laurentCoeff G r ρ * z ^ r‖) ∧
      HasSum (fun r : ℤ ↦ laurentCoeff G r ρ * z ^ r) (G z)) := by
  have hA : ∀ R : ℝ, DifferentiableOn ℂ G (annulus r₁ R) := fun R ↦ hG.mono fun z hz ↦ hz.1
  refine ⟨fun r ρ₁ ρ₂ h1 h2 ↦ ?_, fun {ρ} h z hz ↦ ?_⟩
  · exact laurent_expansion_annulus.1 (r₂ := max ρ₁ ρ₂ + 1) hr (hA _) r h1
      (by linarith [le_max_left ρ₁ ρ₂]) h2 (by linarith [le_max_right ρ₁ ρ₂])
  · exact (laurent_expansion_annulus.2.2.1 (r₂ := max ρ ‖z‖ + 1) hr (hA _) h
      (by linarith [le_max_left ρ ‖z‖])).1 z ⟨hz, by linarith [le_max_right ρ ‖z‖]⟩

end MockTheta.MockThetaConjectures.Hickerson
