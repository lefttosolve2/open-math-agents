import OMAStatements.S_mse_1851128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1851128.main := by
  intro n _
  have hall : ∀ x : ZMod 120, x ^ 5 - 5 * x ^ 3 + 4 * x = 0 := by decide +kernel
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ 5 - 5 * (n : ℤ) ^ 3 + 4 * (n : ℤ)) 120).mp
    (by push_cast; exact hall _)
  exact_mod_cast h2
