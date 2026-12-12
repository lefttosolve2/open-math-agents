import OMAStatements.S_mse_870737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_870737.main := by
  intro a b c d h
  refine ⟨a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_⟩
  have hd : d = -(a + b + c) := by linarith
  subst hd
  ring
