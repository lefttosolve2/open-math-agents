import OMAStatements.S_mo_372353
import Mathlib

-- Every term is negative because exp is increasing and (2j+2)^2 > (2j+1)^2; the range is
-- nonempty.

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  apply Finset.sum_neg
  · intro j _
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h : Real.exp (-((2 * (j : ℝ) + 2) ^ 2)) < Real.exp (-((2 * (j : ℝ) + 1) ^ 2)) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    linarith
  · exact Finset.nonempty_range_iff.mpr hn.ne'
