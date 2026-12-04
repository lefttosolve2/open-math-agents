import OMAStatements.S_mse_1526860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1526860.main := by
  intro a b c
  have h : ∀ x y z : ZMod 7, x * y * z * (x ^ 3 - y ^ 3) * (y ^ 3 - z ^ 3) * (z ^ 3 - x ^ 3) = 0 := by decide
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b * c * (a ^ 3 - b ^ 3) * (b ^ 3 - c ^ 3) * (c ^ 3 - a ^ 3)) 7).mp
    (by push_cast; exact h _ _ _)
  exact_mod_cast h2
