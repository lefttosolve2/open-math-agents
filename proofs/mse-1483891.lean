import OMAStatements.S_mse_1483891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1483891.main := by
  intro p q r _ _ hpq hcons hr h
  exact hcons r (by omega) (by omega) hr
