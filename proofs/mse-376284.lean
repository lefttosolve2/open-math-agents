import OMAStatements.S_mse_376284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_376284.main := by
  have inner : ∀ k : ℕ, (∑ j ∈ Finset.Icc 1 k, (j : ℚ)) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, inner]; push_cast; ring
