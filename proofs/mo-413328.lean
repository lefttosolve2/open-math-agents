import OMAStatements.S_mo_413328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨fun t x y => ?_, fun x y => ⟨?_, ?_⟩, ?_, Real.two_pi_pos.ne'⟩
  · simp only [OMA.S_mo_413328.flow]
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  · simp [OMA.S_mo_413328.flow]
  · simp [OMA.S_mo_413328.flow]
  · have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    have h2 := h1.sin
    have h3 : (fun t => (OMA.S_mo_413328.flow t 1 0).2) = fun t => Real.sin (2 * Real.pi * t) := by
      funext t
      simp [OMA.S_mo_413328.flow]
    rw [h3]
    exact h2.congr_deriv (by simp)
