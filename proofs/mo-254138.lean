import OMAStatements.S_mo_254138
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have hstep : 2 * max (x (k + 1) - x k) 0 = |x (k + 1) - x k| + (x (k + 1) - x k) := by
      rcases le_total 0 (x (k + 1) - x k) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    linarith
