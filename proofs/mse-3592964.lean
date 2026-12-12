import OMAStatements.S_mse_3592964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3592964.main := by
  intro f h1 h2 x
  calc f (x + 4) = f (4 + x) := by rw [add_comm]
    _ = f (4 - x) := (h2 x).symm
    _ = f (2 + (2 - x)) := by congr 1; ring
    _ = f (2 - (2 - x)) := (h1 (2 - x)).symm
    _ = f x := by congr 1; ring
