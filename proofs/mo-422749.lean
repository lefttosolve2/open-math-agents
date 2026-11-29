import OMAStatements.S_mo_422749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422749.main := by
  intro c m hc
  have hp : 0 < (1 + c ^ 2) ^ m := by positivity
  refine ⟨hp, ?_, ?_⟩
  · calc
      (1 + c ^ 2) ^ m = 1 * (1 + c ^ 2) ^ m := by ring
      _ < c * (1 + c ^ 2) ^ m := by
        exact Nat.mul_lt_mul_of_pos_right hc hp
  · calc
      (1 + c ^ 2) ^ (2 * m + 1) =
          (1 + c ^ 2) ^ (m * 2 + 1) := by congr 1; omega
      _ = ((1 + c ^ 2) ^ m) ^ 2 * (1 + c ^ 2) := by
        rw [pow_add, pow_mul, pow_one]
      _ = ((1 + c ^ 2) ^ m) ^ 2 + (c * (1 + c ^ 2) ^ m) ^ 2 := by
        ring
