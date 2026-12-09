import OMAStatements.S_mse_1102017
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1102017.main := by
  intro a b c h
  have key : ∀ x y z : ZMod 2, x ^ 2 + y ^ 2 = z ^ 2 → x * y * z = 0 := by decide
  have h2 : ((a * b * c : ℤ) : ZMod 2) = 0 := by
    push_cast
    exact key _ _ _ (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) h)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  exact even_iff_two_dvd.mpr (by exact_mod_cast h2)
