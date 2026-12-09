import Mathlib

/-!
# Holomorphic primitives on the upper half plane

Shared definitions (used by `SeventhOrder` and `HarmonicMaass`).
TeX: Lemma `p4:lem:Hprimitive` (Chapter 5, §5.8 The period integral (Zwegers 4.6)).

Every holomorphic function on the upper half plane `ℍ` has a holomorphic primitive there. The
declaration keeps the `SeventhOrder` name `MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive` but lives in the
Kernel so that it can be used without importing `SeventhOrder` (the TeX's Lemma `p2:lem:Gprim` in §3.7
needs the same fact).

## Main declarations
* `MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive` — existence of a holomorphic primitive on `ℍ`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.8.6`.
-/

namespace MockTheta.SeventhOrder

open Set

/-! ### Row 5.8.6: Primitives on the upper half plane (`p4:lem:Hprimitive`) -/

section UHPPrimitiveAux

open Metric Complex

private lemma uhp_of_mem_ball {R : ℝ} {w : ℂ} (hw : w ∈ ball (I * R) R) : 0 < w.im := by
  rw [mem_ball, dist_eq] at hw
  have h := abs_im_le_norm (w - I * R)
  have him : (w - I * R).im = w.im - R := by simp
  rw [him] at h
  have := abs_lt.mp (lt_of_le_of_lt h hw)
  linarith

private lemma ball_uhp_mono {R R' : ℝ} (h : R ≤ R') : ball (I * R) R ⊆ ball (I * R') R' := by
  intro w hw
  rw [mem_ball] at hw ⊢
  have hd : dist (I * (R : ℂ)) (I * R') = R' - R := by
    rw [dist_eq, ← mul_sub, norm_mul, norm_I, one_mul, ← ofReal_sub, norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  linarith [dist_triangle w (I * (R : ℂ)) (I * R')]

private lemma I_mem_ball_uhp {R : ℝ} (hR : 1 ≤ R) : I ∈ ball (I * R) R := by
  rw [mem_ball, dist_eq]
  have : I - I * R = I * ((1 - R : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

private lemma mem_ball_uhp {z : ℂ} (hz : 0 < z.im) :
    z ∈ ball (I * (((z.re ^ 2 + z.im ^ 2) / z.im + 1 : ℝ) : ℂ)) ((z.re ^ 2 + z.im ^ 2) / z.im + 1) := by
  set R : ℝ := (z.re ^ 2 + z.im ^ 2) / z.im + 1 with hR
  have hR0 : 0 < R := by positivity
  have hRy : R * z.im = z.re ^ 2 + z.im ^ 2 + z.im := by
    rw [hR, add_mul, div_mul_cancel₀ _ hz.ne']; ring
  rw [mem_ball, dist_eq]
  refine lt_of_pow_lt_pow_left₀ 2 hR0.le ?_
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  nlinarith

end UHPPrimitiveAux

open Metric Complex in
/-- **Lemma 5.8.6** (`p4:lem:Hprimitive`). Every holomorphic function `f : ℍ → ℂ` has a
holomorphic primitive `F` on `ℍ` with `F' = f`, and for every `C¹` path `γ : [0, 1] → ℍ`,
`∫₀¹ f(γ(t)) γ'(t) dt = F(γ(1)) - F(γ(0))`. -/
theorem upperHalfPlane_hasPrimitive {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → deriv F z = f z) ∧
      (∀ γ : ℝ → ℂ,
        ContinuousOn γ (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).im) →
        DifferentiableOn ℝ γ (Icc 0 1) →
        ContinuousOn (deriv γ) (Icc 0 1) →
        (∫ t in (0 : ℝ)..1, f (γ t) * deriv γ t) = F (γ 1) - F (γ 0)) := by
  have hG : ∀ R : ℝ, ∃ g : ℂ → ℂ,
      1 ≤ R → g I = 0 ∧ ∀ z ∈ ball (I * (R : ℂ)) R, HasDerivAt g (f z) z := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨g, hg0, hg⟩ :=
        (hf.mono fun w hw ↦ uhp_of_mem_ball hw).isExactOn_ball.with_val_at I 0
      exact ⟨g, fun _ ↦ ⟨hg0, hg⟩⟩
    · exact ⟨0, fun h ↦ absurd h hR⟩
  choose G hG using hG
  have cons : ∀ R R' : ℝ, 1 ≤ R → R ≤ R' → EqOn (G R) (G R') (ball (I * (R : ℂ)) R) := by
    intro R R' hR hRR'
    have hR' : 1 ≤ R' := hR.trans hRR'
    have sub := ball_uhp_mono hRR'
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected ?_ ?_ ?_
      (I_mem_ball_uhp hR) ((hG R hR).1.trans (hG R' hR').1.symm)
    · intro w hw; exact ((hG R hR).2 w hw).differentiableAt.differentiableWithinAt
    · intro w hw; exact ((hG R' hR').2 w (sub hw)).differentiableAt.differentiableWithinAt
    · intro w hw; rw [((hG R hR).2 w hw).deriv, ((hG R' hR').2 w (sub hw)).deriv]
  set Rf : ℂ → ℝ := fun z ↦ (z.re ^ 2 + z.im ^ 2) / z.im + 1 with hRf_def
  have hRf : ∀ z : ℂ, 0 < z.im → 1 ≤ Rf z := fun z hz ↦ by
    simp only [Rf]; have : 0 ≤ (z.re ^ 2 + z.im ^ 2) / z.im := by positivity
    linarith
  have hmem : ∀ z : ℂ, 0 < z.im → z ∈ ball (I * (Rf z : ℂ)) (Rf z) := fun z hz ↦ mem_ball_uhp hz
  set F : ℂ → ℂ := fun z ↦ G (Rf z) z with hF_def
  have hloc : ∀ z : ℂ, 0 < z.im → ∀ w ∈ ball (I * (Rf z : ℂ)) (Rf z), F w = G (Rf z) w := by
    intro z hz w hw
    have hwU : 0 < w.im := uhp_of_mem_ball hw
    rcases le_total (Rf w) (Rf z) with h | h
    · exact cons _ _ (hRf w hwU) h (hmem w hwU)
    · exact (cons _ _ (hRf z hz) h hw).symm
  have hderF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z := by
    intro z hz
    refine ((hG (Rf z) (hRf z hz)).2 z (hmem z hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (hmem z hz)] with w hw using hloc z hz w hw
  refine ⟨F, fun z hz ↦ (hderF z hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ (hderF z hz).deriv, ?_⟩
  intro γ hγc hγU hγd hγ'c
  have hcomp : ContinuousOn (fun t ↦ F (γ t)) (Icc 0 1) := fun t ht ↦
    (hderF _ (hγU t ht)).continuousAt.comp_continuousWithinAt (hγc t ht)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcomp ?_ ?_
  · intro t ht
    have hγt : HasDerivAt γ (deriv γ t) t :=
      (hγd.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    exact (hderF _ (hγU t (Ioo_subset_Icc_self ht))).comp t hγt
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hf.continuousOn.comp hγc fun t ht ↦ hγU t ht).mul hγ'c

end MockTheta.SeventhOrder
