import OMAStatements.S_mse_719989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_719989.main := by
  intro n k
  show (n + 1 + 1).choose (k + 1 + 1) = n.choose (k + 1 + 1) + 2 * n.choose (k + 1) + n.choose k
  rw [Nat.choose_succ_succ' (n + 1) (k + 1), Nat.choose_succ_succ' n k, Nat.choose_succ_succ' n (k + 1)]
  ring
