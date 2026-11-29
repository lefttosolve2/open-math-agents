import OMAStatements.S_mo_350709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro a b c s hab h
  show a ≤ a * s ^ 2 + b * c ^ 2 ∧ a * s ^ 2 + b * c ^ 2 ≤ b ∧
    (b - a) * s ^ 2 = b - (a * s ^ 2 + b * c ^ 2) ∧ (b - a) * c ^ 2 = (a * s ^ 2 + b * c ^ 2) - a
  have e3 : (b - a) * s ^ 2 = b - (a * s ^ 2 + b * c ^ 2) := by linear_combination b * h
  have e4 : (b - a) * c ^ 2 = (a * s ^ 2 + b * c ^ 2) - a := by linear_combination (-a) * h
  have n3 := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg s)
  have n4 := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg c)
  exact ⟨by linarith, by linarith, e3, e4⟩
