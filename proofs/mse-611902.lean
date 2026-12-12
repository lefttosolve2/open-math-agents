import OMAStatements.S_mse_611902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_611902.main := by
  refine ⟨fun x => mul_comm _ _, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · linear_combination (-1 : ℤ) * h
  · exact mul_left_cancel₀ y.2 (by linear_combination z.1.2 * h1 + x.1.2 * h2)
