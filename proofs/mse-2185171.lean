import OMAStatements.S_mse_2185171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2185171.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.add_sub_cancel, pow_succ]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at ih
    rw [Nat.factorial_succ]
    nlinarith [Nat.factorial_pos m]
