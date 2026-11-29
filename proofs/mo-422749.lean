import OMAStatements.S_mo_422749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422749.main := by
  intro c m hc
  have hk : 0 < (1 + c ^ 2) ^ m := by positivity
  refine ⟨hk, ?_, ?_⟩
  · calc (1 + c ^ 2) ^ m = 1 * (1 + c ^ 2) ^ m := by ring
      _ < c * (1 + c ^ 2) ^ m := Nat.mul_lt_mul_of_pos_right hc hk
  · ring
