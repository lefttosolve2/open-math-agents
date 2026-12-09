import OMAStatements.S_mse_164611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_164611.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    obtain ⟨m, hm⟩ := ih
    rw [hm]
    exact ⟨(k + 1) * (2 * k + 1) * m, by ring⟩
