import OMAStatements.S_mo_359739
import Mathlib

open OMA.S_mo_359739

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => simp [u]
  | succ k ih =>
    have h1 : (1:ℝ) ≤ u k := by
      have : (0:ℝ) ≤ (k:ℝ)/4 := by positivity
      linarith
    have h2 := Real.quadratic_le_exp_of_nonneg (x := u k) (by linarith)
    have h3 : u (k+1) = Real.exp (u k) - 1 := rfl
    rw [h3]
    push_cast
    nlinarith
