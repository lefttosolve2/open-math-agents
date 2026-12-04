import OMAStatements.S_mse_497859
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_497859.main := by
  intro n
  have hall : ∀ x : ZMod 3, x * (x + 1) * (x + 2) = 0 := by decide
  exact (ZMod.natCast_eq_zero_iff (n * (n + 1) * (n + 2)) 3).mp (by push_cast; exact hall _)
