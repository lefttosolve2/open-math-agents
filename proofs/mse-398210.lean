import OMAStatements.S_mse_398210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_398210.main := by
  intro k a b
  have key : ∀ x y : ZMod 8, x ^ 2 + 5 * y ^ 2 ≠ 3 ∧ x ^ 2 + 5 * y ^ 2 ≠ 7 := by decide
  constructor
  · intro h
    have h3 : ((a ^ 2 + 5 * b ^ 2 : ℤ) : ZMod 8) = ((3 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff' _ _ 8).mpr (by omega)
    push_cast at h3
    exact (key a b).1 h3
  · intro h
    have h7 : ((a ^ 2 + 5 * b ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff' _ _ 8).mpr (by omega)
    push_cast at h7
    exact (key a b).2 h7
