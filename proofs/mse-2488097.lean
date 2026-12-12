import OMAStatements.S_mse_2488097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2488097.main := by
  intro a b n ha hb
  have hn1 : n ≠ 1 := by
    rintro rfl
    omega
  rw [Nat.mul_mod, ha, hb, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · exact Nat.mod_eq_of_lt (by omega)
