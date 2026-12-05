import OMAStatements.S_mo_87914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  have h1 : f - g ^ 2 = h ^ 2 := by rw [hf]; ring
  refine ⟨by rw [hf]; positivity, by rw [hf]; nlinarith [sq_nonneg h], ?_⟩
  rw [h1, Real.sqrt_sq_eq_abs]
  rcases le_total 0 h with hh | hh
  · left; rw [abs_of_nonneg hh]
  · right; rw [abs_of_nonpos hh]; ring
