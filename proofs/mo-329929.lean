import OMAStatements.S_mo_329929
import Mathlib

open OMA.S_mo_329929


theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M+1)*x, by simp, fun x y => ⟨?_, hasDerivAt_const _ _, by ring⟩, ?_⟩
  · simpa using (hasDerivAt_id x).const_mul (M+1)
  · rw [intervalIntegral.integral_const, abs_of_nonneg (by linarith : (0:ℝ) ≤ M+1), smul_eq_mul]
    linarith
