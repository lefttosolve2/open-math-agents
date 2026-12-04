import OMAStatements.S_mo_441973
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have e : (fun x : ℝ => (0 : ℝ)^2 - x^2 * (x - 1)) = fun x => -(x^3) + x^2 := by
      funext x; ring
    rw [e]
    exact ((hasDerivAt_pow 3 (0:ℝ)).neg.add (hasDerivAt_pow 2 (0:ℝ))).congr_deriv (by norm_num)
  · have e : (fun y : ℝ => y^2 - (0 : ℝ)^2 * (0 - 1)) = fun y => y^2 := by
      funext y; ring
    rw [e]
    exact (hasDerivAt_pow 2 (0:ℝ)).congr_deriv (by norm_num)
