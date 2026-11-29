import OMAStatements.S_mo_77514
import Mathlib

/-!
# Eigenfunctions `cos ((4k+1) x)` with eigenvalues `1/(4k+1)`

For `λ = 4k + 1` (never zero for an integer `k`) take `f y = cos (λ y)`. Then
`∫_0^(π/2 - x) cos (λ y) dy = sin (λ (π/2 - x)) / λ`, and
`λ (π/2 - x) = (π/2 - λ x) + k (2π)`, so the sine equals `cos (λ x)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_77514.main := by
  intro k
  have hl : (4 * (k : ℝ) + 1) ≠ 0 := by
    have h : (4 * k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast h
  refine ⟨fun y => Real.cos ((4 * (k : ℝ) + 1) * y), ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩, ?_⟩
  intro x _
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / 2 - x)
    (f := Real.cos) hl
  show ∫ y in (0 : ℝ)..(Real.pi / 2 - x), Real.cos ((4 * (k : ℝ) + 1) * y) =
    1 / (4 * (k : ℝ) + 1) * Real.cos ((4 * (k : ℝ) + 1) * x)
  rw [h, integral_cos, mul_zero, Real.sin_zero, sub_zero]
  have e : (4 * (k : ℝ) + 1) * (Real.pi / 2 - x) =
      (Real.pi / 2 - (4 * (k : ℝ) + 1) * x) + (k : ℝ) * (2 * Real.pi) := by ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two_sub, smul_eq_mul, one_div]
