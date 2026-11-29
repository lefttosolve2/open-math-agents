import OMAStatements.S_mo_350709
import Mathlib

open OMA.S_mo_350709

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro a b c s hab h
  have e1 : (b - a) * s ^ 2 = b - (a * s ^ 2 + b * c ^ 2) := by linear_combination b * h
  have e2 : (b - a) * c ^ 2 = a * s ^ 2 + b * c ^ 2 - a := by linear_combination (-a) * h
  have p1 := mul_nonneg (sub_nonneg.2 hab) (sq_nonneg c)
  have p2 := mul_nonneg (sub_nonneg.2 hab) (sq_nonneg s)
  exact ⟨by linarith, by linarith, e1, e2⟩
