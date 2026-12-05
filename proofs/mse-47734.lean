import OMAStatements.S_mse_47734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_47734.main := by
  intro n
  have hall : ∀ x : ZMod 6, 2 * x ^ 3 + 3 * x ^ 2 + x = 0 := by decide
  exact (ZMod.natCast_eq_zero_iff (2 * n ^ 3 + 3 * n ^ 2 + n) 6).mp (by push_cast; exact hall _)
