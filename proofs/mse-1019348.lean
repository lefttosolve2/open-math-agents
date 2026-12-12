import OMAStatements.S_mse_1019348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1019348.main := by
  intro n h
  have hn : (n : ZMod 5) ≠ 0 := by
    intro h0
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp h0
    exact h (by exact_mod_cast h')
  have hz : ((n ^ 4 - 1 : ℤ) : ZMod 5) = 0 := by
    push_cast
    generalize (n : ZMod 5) = x at hn ⊢
    revert x hn
    decide
  have h8 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz
  exact_mod_cast h8
