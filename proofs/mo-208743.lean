import OMAStatements.S_mo_208743
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  have h := integral_gaussian_Ioi (1 : ℝ)
  simp only [div_one, neg_mul, one_mul] at h
  exact h
