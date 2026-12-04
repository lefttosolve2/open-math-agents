import OMAStatements.S_mo_413328
import Mathlib

open OMA.S_mo_413328 in
theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨fun t x y => ?_, fun x y => ⟨?_, ?_⟩, ?_, by positivity⟩
  · simp only [flow]
    have := Real.sin_sq_add_cos_sq (2*Real.pi*t)
    linear_combination (x^2+y^2) * this
  · simp [flow]
  · simp [flow]
  · simp only [flow, mul_one, mul_zero, add_zero]
    have h1 : HasDerivAt (fun t : ℝ => 2*Real.pi*t) (2*Real.pi) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)
    have := h1.sin
    exact this.congr_deriv (by simp)
