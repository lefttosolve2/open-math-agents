import OMAStatements.S_mse_353596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_353596.main := by
  intro x y h
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 13) h
  push_cast at h'
  rw [ZMod.pow_card] at h'
  have h2 : (1 : ZMod 13) = 13 * ((x : ZMod 13) + (y : ZMod 13) ^ 6) := by
    rw [← h']
    ring
  rw [show (13 : ZMod 13) = 0 from rfl, zero_mul] at h2
  exact one_ne_zero h2
