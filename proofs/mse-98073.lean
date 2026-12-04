import OMAStatements.S_mse_98073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_98073.main := by
  intro T h
  ext n
  simp only [Set.mem_univ, iff_true]
  induction n using Nat.strong_induction_on with
  | _ n ih => exact h n ih
