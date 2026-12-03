import OMAStatements.S_mo_413328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x y
    simp only [OMA.S_mo_413328.flow]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    linear_combination (x ^ 2 + y ^ 2) * this
  · intro x y
    simp [OMA.S_mo_413328.flow]
  · simp only [OMA.S_mo_413328.flow, mul_one, mul_zero, add_zero]
    have h : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (2 * Real.pi)
    have := h.sin
    simpa using this
  · exact mul_ne_zero two_ne_zero Real.pi_ne_zero
