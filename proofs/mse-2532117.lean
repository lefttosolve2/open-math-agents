import OMAStatements.S_mse_2532117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2532117.main := by
  intro a b hb
  exact ⟨a, Nat.lt_pow_self hb⟩
