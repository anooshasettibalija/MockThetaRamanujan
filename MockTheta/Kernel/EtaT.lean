import Mathlib

/-!
# The `T`-law of the Dedekind eta function

Shared definitions (used by `LerchSums`, `ThirdOrder`, `SeventhOrder` and `ThirdSeventhVectors`).
TeX: first law of Lemma `p1:lem:eta-laws` (Chapter 2, §2.3 The Jacobi theta function `ϑ`).

For Mathlib's `ModularForm.eta` (`η z = qParam 24 z * ∏' n, (1 - qParam 1 z ^ (n + 1))`):
`η (z + 1) = e^{πi/12} η z`. The proof is the one in the TeX: `q = qParam 1 z` is unchanged by
`z ↦ z + 1`, and `q^{1/24} = qParam 24 z` is multiplied by `e^{2πi/24}`. It holds for every `z : ℂ`.

## Main declarations
* `eta_add_one` — `η (z + 1) = e^{πi/12} η z`.

## Numbered statements
None; this file contains a helper lemma only. Row 2.3.6 `eta_T_and_S` also needs the `S`-law
(not proved here) and is stated for the TeX's own `η`.
-/

namespace MockTheta.Kernel

open Complex Real Function.Periodic ModularForm

/-- `qParam h` is periodic with period `h`. -/
private lemma qParam_add_period (h : ℝ) (hh : h ≠ 0) (z : ℂ) : qParam h (z + h) = qParam h z := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [qParam, qParam, mul_add, add_div, Complex.exp_add,
    show 2 * π * I * (h : ℂ) / h = 2 * π * I from by field_simp, Complex.exp_two_pi_mul_I,
    mul_one]

/-- The `T`-law of the Dedekind eta function: `η (z + 1) = e^{πi/12} η z`. -/
theorem eta_add_one (z : ℂ) : η (z + 1) = cexp (π * I / 12) * η z := by
  have hq : qParam 1 (z + 1) = qParam 1 z := by exact_mod_cast qParam_add_period 1 one_ne_zero z
  have h24 : qParam 24 (z + 1) = cexp (π * I / 12) * qParam 24 z := by
    rw [qParam, qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, eta_q, hq, h24, mul_assoc]

end MockTheta.Kernel
