import OMAStatements.S_mse_1447539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1447539.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have e : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [e, pow_succ, Nat.factorial_succ]
    obtain ⟨c, hc⟩ := ih
    exact ⟨c * (2 * k + 1), by rw [show 2 ^ k * 2 * ((k + 1) * k.factorial) * (c * (2 * k + 1)) = (2 * k + 2) * (2 * k + 1) * (2 ^ k * k.factorial * c) by ring, ← hc]⟩
