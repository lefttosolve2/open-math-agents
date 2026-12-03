import OMAStatements.S_mo_430877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  refine ⟨fun t => ⟨Real.cos_sq_add_sin_sq t, Real.hasDerivAt_cos t, Real.hasDerivAt_sin t⟩, ?_⟩
  have h (t : ℝ) : Real.sqrt ((-Real.sin t)^2 + (Real.cos t)^2) = 1 := by
    rw [neg_sq, add_comm, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
