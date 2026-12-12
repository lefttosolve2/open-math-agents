import OMAStatements.S_mse_2162888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2162888.main := by
  intro a b c h
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  have h' := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at h'
  have key : ∀ x y z : ZMod 2, x ^ 2 + y ^ 2 = z ^ 2 → x + y + z = 0 := by decide
  exact key _ _ _ h'
