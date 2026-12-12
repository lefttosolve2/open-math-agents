import OMAStatements.S_mse_1077939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1077939.main := by
  intro h
  have := (h 0 1 {1} {0}).1 (Set.pair_comm _ _)
  exact absurd this.1 (by norm_num)
