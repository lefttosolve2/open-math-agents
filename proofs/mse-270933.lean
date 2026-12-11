import OMAStatements.S_mse_270933
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_270933.main := by
  intro n X Y h
  ext i j
  have h1 := congrFun (congrFun h i) j
  have h2 := congrFun (congrFun h j) i
  simp [Matrix.add_apply] at h1 h2
  linarith
