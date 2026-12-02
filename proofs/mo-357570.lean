import OMAStatements.S_mo_357570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357570.main := by
  have h := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h
  exact h
