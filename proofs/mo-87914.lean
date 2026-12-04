import OMAStatements.S_mo_87914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  subst hf
  refine ⟨by positivity, by nlinarith [sq_nonneg h], ?_⟩
  have e : g ^ 2 + h ^ 2 - g ^ 2 = h ^ 2 := by ring
  rw [e, Real.sqrt_sq_eq_abs]
  rcases abs_cases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · left
    rw [h1]
  · right
    rw [h1, neg_neg]
