import OMAStatements.S_mse_1860162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1860162.main := by
  intro n
  apply (Nat.modEq_iff_dvd' (Nat.le_self_pow (by norm_num) n)).mp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have key : ∀ a : ZMod 10, a = a ^ 17 := by decide
  exact key _
