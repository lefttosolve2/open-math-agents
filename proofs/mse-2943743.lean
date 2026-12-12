import OMAStatements.S_mse_2943743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2943743.main := by
  intro n h
  have e : n ^ 2 + 3 * n + 1 = n * (n + 1) + 2 * n + 1 := by ring
  rw [e] at h
  have h2 : Even (n * (n + 1) + 2 * n) := (Int.even_mul_succ_self n).add (even_two_mul n)
  exact (Int.not_even_iff_odd.2 h2.add_one) h
