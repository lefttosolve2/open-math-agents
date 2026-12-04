import OMAStatements.S_mse_575227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_575227.main := by
  intro n _
  have key : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (3 : ℝ) / 4 ^ i = 1 - 1 / 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  rw [key]
  have h : (0 : ℝ) < 1 / 4 ^ n := by positivity
  linarith
