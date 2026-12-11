import OMAStatements.S_mse_1551702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1551702.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (2 * (n + 1)).factorial = (2 * n + 1 + 1) * ((2 * n + 1) * (2 * n).factorial) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    obtain ⟨c, hc⟩ := ih
    exact ⟨(n + 1) * ((2 * n + 1) * c), by rw [e, hc]; ring⟩
