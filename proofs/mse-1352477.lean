import OMAStatements.S_mse_1352477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1352477.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have f1 : Nat.factorial (2 * (k + 1)) = (2 * k + 2) * (2 * k + 1) * Nat.factorial (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    refine ⟨c * (2 * k + 1), ?_⟩
    rw [f1, hc, Nat.factorial_succ, pow_succ]
    ring
