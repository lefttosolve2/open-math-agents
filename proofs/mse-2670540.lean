import OMAStatements.S_mse_2670540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2670540.main := by
  intro x y z
  simp [Matrix.det_fin_three] <;> ring
