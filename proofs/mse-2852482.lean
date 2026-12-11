import OMAStatements.S_mse_2852482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2852482.main := by
  intro H h5 h7
  rw [eq_top_iff]
  intro x _
  have e : x = 5 * (3 * x) + 7 * (-2 * x) := by ring
  rw [e]
  exact H.add_mem (h5 _) (h7 _)
