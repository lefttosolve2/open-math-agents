import OMAStatements.S_mo_396775
import Mathlib

/-!
Split on x ≤ y or y ≤ x. In the first case min/max = x/y and |log x - log y| = log y - log x,
so the right side is exp (log x - log y) = x / y; the other case is symmetric.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := by
  intro x y hx hy
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h,
      abs_of_nonpos (sub_nonpos.2 (Real.log_le_log hx h)), neg_neg, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hy]
  · rw [min_eq_right h, max_eq_left h,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy h)), neg_sub, Real.exp_sub,
      Real.exp_log hy, Real.exp_log hx]
