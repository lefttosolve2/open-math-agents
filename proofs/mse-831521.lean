import OMAStatements.S_mse_831521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_831521.main := by
  intro n
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℚ) ^ 2 = ((m : ℚ) - 1) * m * (2 * m - 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega), h, h]
  push_cast
  ring
