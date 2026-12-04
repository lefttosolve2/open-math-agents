import OMAStatements.S_mse_521861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_521861.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 2 = k + 1 + 1 from rfl, Nat.factorial_succ (k + 1)]
    have hf : ((Nat.factorial (k + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
