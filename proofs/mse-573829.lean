import OMAStatements.S_mse_573829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_573829.main := by
  intro n
  have hall : ∀ x : ZMod 9, x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = -1 := by decide
  rcases hall n with h | h | h
  · left
    exact (ZMod.intCast_eq_intCast_iff (n ^ 3) 0 9).mp (by push_cast; exact h)
  · right; left
    exact (ZMod.intCast_eq_intCast_iff (n ^ 3) 1 9).mp (by push_cast; exact h)
  · right; right
    exact (ZMod.intCast_eq_intCast_iff (n ^ 3) (-1) 9).mp (by push_cast; exact h)
