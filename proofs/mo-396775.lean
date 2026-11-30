import OMAStatements.S_mo_396775
import Mathlib

/-!
# mo-396775: the one-dimensional min-max kernel in logarithmic coordinates

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/396775

Proof. If `x ≤ y` then `log x ≤ log y`, so `-|log x - log y| = log x - log y` and
`exp (log x - log y) = x / y = min x y / max x y`. The case `y ≤ x` is symmetric.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := by
  intro x y hx hy
  rcases le_total x y with h | h
  · have hl : Real.log x ≤ Real.log y := Real.log_le_log hx h
    rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith), neg_neg, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hy]
  · have hl : Real.log y ≤ Real.log x := Real.log_le_log hy h
    rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith), neg_sub, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hy]
