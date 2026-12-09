import OMAStatements.S_mo_200925
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn h
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [div_pow, h, hs]
  simp
  field_simp
