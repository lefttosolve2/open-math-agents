import OMAStatements.S_mse_1458391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1458391.main := by
  intro n x
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨(x + 1) * k + n, ?_⟩
    have h : (x + 1) ^ n = x ^ 2 * k + n * x + 1 := by linarith
    rw [pow_succ, h]
    push_cast
    ring
