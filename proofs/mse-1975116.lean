import OMAStatements.S_mse_1975116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1975116.main := by
  intro x h
  have hall : ∀ a : ZMod 5, a ^ 2 ≠ 3 := by decide
  have h2 := (ZMod.intCast_eq_intCast_iff (x ^ 2) 3 5).mpr h
  push_cast at h2
  exact hall _ h2
