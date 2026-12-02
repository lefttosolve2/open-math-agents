import OMAStatements.S_mse_1250881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1250881.main := by
  intro x y h
  subst h
  have h1 := Real.arsinh_sinh y
  rw [Real.arsinh, add_comm (1 : ℝ)] at h1
  exact h1.symm
