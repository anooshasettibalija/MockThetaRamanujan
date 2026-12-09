import MockTheta.HarmonicMaass.RadialBoundTeXReading

/-!
# Index: the TeX reading of "radially bounded"

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.5 The core theorem (definition of "radially bounded", TeX l. 25042–25043;
Lemma 9.5.3), §9.7 Ramanujan's condition (R3) (Corollary 9.7.2).

Imports `MockTheta.HarmonicMaass.RadialBoundTeXReading` and displays its declarations with
`#check`: the TeX reading of "radially bounded at `r`" (`p8:sec:core`),
`HarmonicMaass.RadiallyBoundedAtTeX Φ r := ∃ C, ∀ t, 0 < t → t ≤ 1 → ‖Φ (r + t I)‖ ≤ C`, and:
- `HarmonicMaass.radiallyBoundedAt_iff_TeX`: for `Φ` continuous on `ℍ` it is equivalent to the existing
  `HarmonicMaass.RadiallyBoundedAt` (bound on some `(0, t₀)`);
- `HarmonicMaass.exists_radiallyBoundedAt_not_TeX`: in general the existing predicate is strictly weaker;
- `HarmonicMaass.nonholomorphic_part_radially_bounded_unconditional_TeX`: the statement of TeX strength
  for row 9.5.3 (no continuity hypothesis needed);
  `HarmonicMaass.nonholomorphic_part_radially_bounded_TeX` is not Lemma 9.5.3 with the hypotheses of the
  TeX: it keeps the extra hypotheses `h`, `θ`, `0 < h`, `0 ≤ θ < 1`, `QuasiPeriodic F h θ` of the
  conditional theorem `HarmonicMaass.nonholomorphic_part_radially_bounded`;
- `HarmonicMaass.R3_for_seventeen_TeX` (row 9.7.2, `(P3)` in the TeX reading).

## Main declarations
None; this file contains only `#check` commands.

## Numbered statements
None; this file contains only `#check` commands.

No existing declaration is modified.
-/

#check @MockTheta.HarmonicMaass.RadiallyBoundedAtTeX
#check @MockTheta.HarmonicMaass.radiallyBoundedAt_iff_TeX
#check @MockTheta.HarmonicMaass.exists_radiallyBoundedAt_not_TeX
#check @MockTheta.HarmonicMaass.nonholomorphic_part_radially_bounded_TeX
#check @MockTheta.HarmonicMaass.nonholomorphic_part_radially_bounded_unconditional_TeX
#check @MockTheta.HarmonicMaass.R3_for_seventeen_TeX
