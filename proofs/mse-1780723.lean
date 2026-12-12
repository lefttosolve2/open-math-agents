import OMAStatements.S_mse_1780723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1780723.main := by
  intro a
  have key : ∀ x : ZMod 273, x ^ 13 = x := by decide +kernel
  have h := (ZMod.intCast_eq_intCast_iff (a ^ 13) a 273).mp (by push_cast; exact key _)
  norm_num at h ⊢
  exact h
