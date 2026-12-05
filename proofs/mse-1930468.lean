import OMAStatements.S_mse_1930468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1930468.main := by
  intro a b c hab hbc hac
  rw [Nat.gcd_mul_right, Nat.gcd_comm b a, hab, one_mul]
  exact Nat.Coprime.mul_right (Nat.Coprime.symm hac) (Nat.Coprime.symm hbc)
