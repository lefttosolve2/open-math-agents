import OMAStatements.S_mse_3155303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3155303.main := by
  intro n
  have key : ∀ k : ℕ, (7 ^ k % 24 = 1 ∧ 5 ^ k % 24 = 1) ∨ (7 ^ k % 24 = 7 ∧ 5 ^ k % 24 = 5) := by
    intro k
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      rw [pow_succ, pow_succ]
      omega
  have := key n
  omega
