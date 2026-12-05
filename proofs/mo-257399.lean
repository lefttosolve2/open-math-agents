import OMAStatements.S_mo_257399
import Mathlib

/-!
# Disproof of the stated angle-metric identity in `mo-257399`

Disproves `OMA.S_mo_257399.main`:
For `a = exp (π / 4 * I)` and `b = -I = exp (-π / 2 * I)`, the quotient is
`b / a = exp (-(3 * π / 4) * I)`. Since `-(3 * π / 4) ∈ (-π, π]`,
`Complex.arg (b / a) = -(3 * π / 4)`, so `e a b = (3 * π / 4) / (2 * π) = 3 / 8 ≠ 3 * π / 4`
(as `π > 3`).
-/

open OMA.S_mo_257399

open OMA.S_mo_257399 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  dsimp only [e] at h
  have hexp_neg : (-Complex.I : ℂ) = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hq : (-Complex.I) / Complex.exp (Real.pi / 4 * Complex.I) =
      Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    rw [hexp_neg, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have harg : Complex.arg ((-Complex.I) / Complex.exp (Real.pi / 4 * Complex.I)) =
      -(3 * Real.pi / 4) := by
    rw [hq, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    constructor <;> linarith [Real.pi_pos]
  rw [harg] at h
  have hpi : (3 * Real.pi / 4) / (2 * Real.pi) = 3 / 8 := by
    field_simp [Real.pi_ne_zero]
    ring
  have habs : |-(3 * Real.pi / 4)| = 3 * Real.pi / 4 := by
    rw [abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
  rw [habs, hpi] at h
  linarith [Real.pi_gt_three]
