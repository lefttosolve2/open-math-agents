import OMAStatements.S_mo_87914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  subst hf
  have e : g ^ 2 + h ^ 2 - g ^ 2 = h ^ 2 := by ring
  refine ⟨by positivity, by nlinarith [sq_nonneg h], ?_⟩
  rw [e, Real.sqrt_sq_eq_abs]
  rcases le_total 0 h with H | H
  · left
    rw [abs_of_nonneg H]
  · right
    rw [abs_of_nonpos H]
    ring
