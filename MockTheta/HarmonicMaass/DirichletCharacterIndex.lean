import MockTheta.HarmonicMaass.DirichletCharacterSpaces

/-!
# Index: harmonic Maass form spaces with a Dirichlet character

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.2 Harmonic Maass forms (row 9.2.4, `p8:def:hmf`, l. 24525–24545, Nebentypus
clause l. 24543–24544), §9.3 The ξ-operator and shadows (Proposition 9.3.3).

Imports `MockTheta.HarmonicMaass.DirichletCharacterSpaces` and displays its main declarations
with `#check`: harmonic Maass form spaces indexed by a Mathlib Dirichlet character
`χ : DirichletCharacter ℂ N`, via `HarmonicMaass.dirichletToInt χ = fun d : ℤ ↦ χ (d : ZMod N)`.

What this adds, precisely:
- For a fixed `χ : DirichletCharacter ℂ N`, `HarmonicMaass.HarmonicMaassFormNebentypus k2 N hN4 χ` is
  `rfl`-equal to the existing `HarmonicMaass.HarmonicMaassForm k2 (Γ₀ N) (dirichletToInt χ)`; the set of
  functions is the same. The change is in the parameter class: a genuine character (periodic
  mod `N`, completely multiplicative, zero off the units) instead of an arbitrary `ℤ → ℂ` or the
  unitarity-only guard of `Extras.Guarded2.HarmonicMaassFormGuarded`
  (`HarmonicMaass.range_dirichletToInt_ssubset_unitNorm`).
- On `Γ₁(N)` every Dirichlet character acts trivially (`(γ 1 1 : ZMod N) = 1`), so
  `HarmonicMaass.HarmonicMaassFormDirichlet` collapses to the trivial-character space
  (`HarmonicMaass.HarmonicMaassFormDirichlet_gamma1_eq`).
- The space-level separation `HarmonicMaass.exists_guarded_space_ne_all_dirichlet_gamma1` is degenerate:
  it is witnessed only by a guarded space whose members all vanish on `ℍ`.

## Main declarations
None; this file contains only `#check` commands.

## Numbered statements
None; this file contains only `#check` commands.

No existing declaration is modified.
-/

#check @MockTheta.HarmonicMaass.dirichletToInt
#check @MockTheta.HarmonicMaass.dirichletToInt_norm_eq_one
#check @MockTheta.HarmonicMaass.HarmonicMaassFormNebentypus
#check @MockTheta.HarmonicMaass.HarmonicMaassFormDirichlet
#check @MockTheta.HarmonicMaass.HarmonicMaassFormNebentypus_eq_HarmonicMaassForm
#check @MockTheta.HarmonicMaass.HarmonicMaassFormDirichlet_eq_Guarded
#check @MockTheta.HarmonicMaass.HarmonicMaassFormNebentypus_eq_harmonicSpace
#check @MockTheta.HarmonicMaass.HarmonicMaassFormDirichlet_gamma1_eq
#check @MockTheta.HarmonicMaass.range_dirichletToInt_ssubset_unitNorm
#check @MockTheta.HarmonicMaass.exists_guarded_space_ne_all_dirichlet_gamma1
#check @MockTheta.HarmonicMaass.thetaZero_two_mul_mem_HarmonicMaassFormNebentypus
#check @MockTheta.HarmonicMaass.xi_of_harmonic_nebentypus
#check @MockTheta.HarmonicMaass.xi_of_harmonic_dirichlet_complete
