import OMAStatements.S_mo_254138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  have h : ∀ i, 2 * max (x (i + 1) - x i) 0 = |x (i + 1) - x i| + (x (i + 1) - x i) := by
    intro i
    rcases le_total (x (i + 1) - x i) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
    Finset.sum_range_sub]
  ring
