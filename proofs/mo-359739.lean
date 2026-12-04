import OMAStatements.S_mo_359739
import Mathlib

-- Induction: exp x - 1 >= x + x^2/2 for x >= 0, and u n >= 1 gives an increment of
-- at least 1/2 >= 1/4.

open OMA.S_mo_359739 in
theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => simp [u]
  | succ n ih =>
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : 1 ≤ u n := by linarith
    have h2 := Real.quadratic_le_exp_of_nonneg (x := u n) (by linarith)
    show 1 + ((n + 1 : ℕ) : ℝ) / 4 ≤ Real.exp (u n) - 1
    push_cast
    nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith : (0 : ℝ) ≤ u n)]
