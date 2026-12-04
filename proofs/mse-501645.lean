import OMAStatements.S_mse_501645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_501645.main := by
  intro d
  have h : ∀ x : ZMod 10, x ^ 13 = x := by decide
  exact (ZMod.intCast_eq_intCast_iff (d ^ 13) d 10).mp (by push_cast; exact h _)
