import OMAStatements.S_mse_586666
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_586666.main := by
  rintro ⟨a, h⟩
  have hall : ∀ x : ZMod 289, x ^ 2 - 3 * x - 19 ≠ 0 := by decide +kernel
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - 3 * a - 19) 289).mpr (by exact_mod_cast h)
  push_cast at h2
  exact hall _ h2
