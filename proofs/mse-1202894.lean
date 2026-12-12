import OMAStatements.S_mse_1202894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1202894.main := by
  intro a
  have h : ∀ x : ZMod 133, x ^ 145 = x := by decide +kernel
  exact (ZMod.intCast_eq_intCast_iff (a ^ 145) a 133).mp (by push_cast; exact h _)
