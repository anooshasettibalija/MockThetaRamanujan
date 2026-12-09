import MockTheta.SeventeenFunctions.Defs

/-!
# How permissive the Eulerian condition is

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.2 Ramanujan's letter, and the three conditions (Definition 7.2.1,
`p6:def:eulerian`, TeX l. 16090–16118).

Shows how permissive the shape condition `SeventeenFunctions.IsEulerian` is. The reason is that an `EulerianTerm` is determined by countable data: integers,
natural numbers and roots of unity (`EulerianFactor.c`); the proof fields are propositions.

## Main declarations
* `isEulerian_zero`, `isEulerian_one`, `isEulerian_natCast` — the constant functions `0`, `1` and
  every natural number `n` are Eulerian.
* `eulerian_countable_on_disc` — there is a countable set `S` of functions such that every
  Eulerian `M` agrees on `‖q‖ < 1` with a member of `S`.
* `countable_isEulerian_const`, `exists_const_not_isEulerian` — only countably many constants are
  Eulerian; in particular some constant is not.

## Numbered statements
None; this file adds facts about row `7.2.1` (declared in `MockTheta.SeventeenFunctions.Defs`),
whose statement is unchanged.

The set of Eulerian functions `ℂ → ℂ` itself is not countable, because `IsEulerian` says nothing
about `‖q‖ ≥ 1`. The TeX class (formal power series, the same data) is countable for the same
reason; that is not a Lean statement. The first two facts were first checked in a scratch file
outside this repository and are reproved here.
-/

namespace MockTheta.SeventeenFunctions

open MockTheta.BaileyChain (qPochhammer)

/-- The roots of unity in `ℂ` form a countable set. -/
theorem rootsOfUnity_countable : {c : ℂ | ∃ N : ℕ, 0 < N ∧ c ^ N = 1}.Countable := by
  have e : {c : ℂ | ∃ N : ℕ, 0 < N ∧ c ^ N = 1} = ⋃ N : ℕ, {c : ℂ | 0 < N ∧ c ^ N = 1} := by
    ext c; simp
  rw [e]
  refine Set.countable_iUnion fun N ↦ ?_
  by_cases hN : 0 < N
  · refine (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.countable.mono ?_
    rintro c ⟨-, hc⟩
    simp [Polynomial.mem_nthRoots hN, hc]
  · simp [hN]

instance : Countable EulerianFactor := by
  have : Countable {c : ℂ | ∃ N : ℕ, 0 < N ∧ c ^ N = 1} := rootsOfUnity_countable.to_subtype
  let φ : EulerianFactor → {c : ℂ | ∃ N : ℕ, 0 < N ∧ c ^ N = 1} × ℕ × ℕ × ℕ :=
    fun f ↦ (⟨f.c, f.hc_root⟩, f.u, f.m, f.s)
  refine Function.Injective.countable (f := φ) ?_
  rintro ⟨c, hc, u, m, hm, s⟩ ⟨c', hc', u', m', hm', s'⟩ h
  simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

instance : Countable EulerianTerm := by
  let φ : EulerianTerm → ℕ × ℤ × ℤ × List EulerianFactor × List EulerianFactor :=
    fun T ↦ (T.α_num, T.β_num, T.γ_num, T.num, T.den)
  refine Function.Injective.countable (f := φ) ?_
  rintro ⟨a, b, c, he, hg, n, d, hd⟩ ⟨a', b', c', he', hg', n', d', hd'⟩ h
  simp only [φ, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Every Eulerian function agrees on the open unit disc with one of countably many functions. -/
theorem eulerian_countable_on_disc :
    ∃ S : Set (ℂ → ℂ), S.Countable ∧
      ∀ M : ℂ → ℂ, IsEulerian M → ∃ F ∈ S, ∀ q : ℂ, ‖q‖ < 1 → M q = F q := by
  refine ⟨Set.range fun (L : List EulerianTerm) (q : ℂ) ↦ (L.map (fun T ↦ T.eval q)).sum,
    Set.countable_range _, fun M ⟨L, hL⟩ ↦ ⟨_, ⟨L, rfl⟩, hL⟩⟩

/-- Only countably many constant functions are Eulerian. -/
theorem countable_isEulerian_const : {a : ℂ | IsEulerian (fun _ ↦ a)}.Countable := by
  refine (Set.countable_range fun (L : List EulerianTerm) ↦
    (L.map (fun T ↦ T.eval 0)).sum).mono ?_
  rintro a ⟨L, hL⟩
  exact ⟨L, (hL 0 (by simp)).symm⟩

/-- Some constant function is not Eulerian. -/
theorem exists_const_not_isEulerian : ∃ a : ℂ, ¬ IsEulerian (fun _ ↦ a) := by
  by_contra h
  push Not at h
  exact not_countable_complex (countable_isEulerian_const.mono fun a _ ↦ h a)

/-- The zero function is Eulerian (empty list). -/
theorem isEulerian_zero : IsEulerian (fun _ ↦ (0 : ℂ)) := ⟨[], fun q _ ↦ by simp⟩

private def ecOneFactor : EulerianFactor := ⟨1, ⟨1, one_pos, by simp⟩, 0, 1, one_pos, 0⟩

private noncomputable def ecOneTerm : EulerianTerm where
  α_num := 0
  β_num := 2
  γ_num := 0
  he_nat := fun n ↦ ⟨n, by push_cast; ring⟩
  he_grow := Or.inr (by norm_num)
  num := [ecOneFactor]
  den := []
  hden_inv := by simp

private theorem ecOneTerm_eval (q : ℂ) : ecOneTerm.eval q = 1 := by
  unfold EulerianTerm.eval
  rw [tsum_eq_single 0]
  · have h0 : ecOneTerm.expNat 0 = 0 := by
      have h := Classical.choose_spec (ecOneTerm.he_nat 0)
      simp only [ecOneTerm] at h
      have h' : ((Classical.choose (ecOneTerm.he_nat 0) : ℕ) : ℚ) = 0 :=
        h.symm.trans (by norm_num)
      unfold EulerianTerm.expNat
      exact_mod_cast h'
    rw [h0]; simp [ecOneTerm, ecOneFactor, qPochhammer]
  · intro n hn
    have : qPochhammer (ecOneFactor.c * q ^ ecOneFactor.u) (q ^ ecOneFactor.m)
        (n + ecOneFactor.s) = 0 := by
      simp only [ecOneFactor, qPochhammer]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)) (by simp)
    simp [ecOneTerm, this]

/-- The constant function `1` is Eulerian (one term; its numerator `(1; q)_n` vanishes for
`n ≥ 1`). -/
theorem isEulerian_one : IsEulerian (fun _ ↦ (1 : ℂ)) :=
  ⟨[ecOneTerm], fun q _ ↦ by simp [ecOneTerm_eval]⟩

/-- Every natural number, as a constant function, is Eulerian (`n` copies of the term for `1`). -/
theorem isEulerian_natCast (n : ℕ) : IsEulerian (fun _ ↦ (n : ℂ)) :=
  ⟨List.replicate n ecOneTerm, fun q _ ↦ by simp [ecOneTerm_eval]⟩

end MockTheta.SeventeenFunctions
