import OMAStatements.S_mse_934977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_934977.main := by
  intro n
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have key : ∀ a : ZMod 3, a * (a + 1) * (a + 5) = 0 := by decide
  exact key _
