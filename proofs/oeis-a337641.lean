import OMAStatements.S_oeis_a337641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a337641.main := by
  intro n
  by_cases h : n < 43
  · interval_cases n <;> decide
  · simp only [OMA.S_oeis_a337641.maxSides]
    rw [List.getD_eq_default _ _ (by simp; omega)]
    omega
