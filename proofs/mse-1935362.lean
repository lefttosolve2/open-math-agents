import OMAStatements.S_mse_1935362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1935362.main := by
  intro n
  have hodd : Odd (4 ^ n + 2 ^ n + 1) := by
    rcases n with _ | k
    · decide
    · rw [Nat.odd_iff, pow_succ, pow_succ]
      omega
  have h8 : Nat.Coprime 8 (4 ^ n + 2 ^ n + 1) := by
    have := (Nat.coprime_two_left.mpr hodd).pow_left 3
    simpa using this
  exact Nat.Coprime.pow_left n h8
