import OMAStatements.S_mse_1242771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1242771.main := by
  intro p hp h
  haveI := Fact.mk hp
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h2 : ((2 ^ p - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_sub h1] at h2
  push_cast at h2
  rw [ZMod.pow_card] at h2
  norm_num at h2
