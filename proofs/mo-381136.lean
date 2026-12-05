import OMAStatements.S_mo_381136
import Mathlib

/-!
The derivative comes from the quotient rule applied to the constant `n` over `r + u` at `u = 0`.
The identity is checked after clearing the denominator `r^2 (r+u)`, using
`(r+u)(r+u)⁻¹ = 1`, `r r⁻¹ = 1` and `r^2 (r^2)⁻¹ = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨?_, ?_⟩
  · have h := (hasDerivAt_const (0 : ℝ) (n : ℝ)).fun_div
      ((hasDerivAt_id' (x := (0 : ℝ))).const_add r) (by rw [add_zero]; exact hr0)
    rw [add_zero, zero_mul, zero_sub, mul_one] at h
    exact h
  · intro u hu
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hr0) hu)]
    linear_combination ((n : ℝ) * r ^ 2) * mul_inv_cancel₀ hu
      - ((n : ℝ) * r * (r + u)) * mul_inv_cancel₀ hr0
      + ((n : ℝ) * u * (r + u)) * mul_inv_cancel₀ (pow_ne_zero 2 hr0)
