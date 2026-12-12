import OMAStatements.S_mse_186539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_186539.main := by
  intro p q
  have h1 : 1 ≤ 2 ^ (p * q) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  zify [h1, h2]
  push_cast
  rw [pow_mul, ← geom_sum_mul ((2 : ℤ) ^ p) q]
  simp_rw [← pow_mul]
  ring
