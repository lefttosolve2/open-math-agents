import OMAStatements.S_mse_23819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_23819.main := by
  intro x n hx
  have h := geom_sum_eq (x := 1 + x) (by intro h; apply hx; linarith) (n + 1)
  rw [h, show (1 + x - 1) = x by ring]
