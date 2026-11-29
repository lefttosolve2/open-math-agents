import OMAStatements.S_mo_248741
import Mathlib

open OMA.S_mo_248741 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_248741.main := by
  refine ⟨?_, by ring, ?_, ?_⟩
  · left
    intro i
    simp only [coeff_add, coeff_X_pow, coeff_one]
    split_ifs <;> omega
  · left
    intro i
    simp only [coeff_add, coeff_X, coeff_one]
    split_ifs <;> omega
  · rintro (h | h)
    · have := h 1
      simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one] at this
    · have := h 0
      simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one] at this
