import OMAStatements.S_mse_2642185
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2642185.main := by
  refine ⟨10, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 10 * (k + 1) ^ 2 ≤ 2 * (10 * k ^ 2) := by nlinarith
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    linarith
