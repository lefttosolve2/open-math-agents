import OMAStatements.S_mse_1466057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1466057.main := by
  have aux : ∀ n : ℕ, 2 * n + 2 ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h := aux n
    rw [pow_succ 2 (n + 1)]
    nlinarith
