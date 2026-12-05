import OMAStatements.S_mo_329929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M + 1) * x, by simp, ?_, ?_⟩
  · intro x y
    refine ⟨?_, hasDerivAt_const y _, zero_mul _⟩
    simpa using (hasDerivAt_id x).const_mul (M + 1)
  · rw [intervalIntegral.integral_const, abs_of_nonneg (by linarith : 0 ≤ M + 1)]
    simp
