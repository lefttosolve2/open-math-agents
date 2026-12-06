import OMAStatements.S_mse_2478113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2478113.main := by
  intro x n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  rw [Nat.add_sub_cancel]
  induction k with
  | zero =>
    show x = (1 + x) ^ (0 + 1) - 1
    ring
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    ring
