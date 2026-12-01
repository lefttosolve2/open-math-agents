import OMAStatements.S_mo_390251
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have hu1 : ¬ IsUnit (X - C (1:ℚ) : ℚ[X]) := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this; omega
  have hu2 : ¬ IsUnit (X + C (1:ℚ) : ℚ[X]) := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_add_C] at this; omega
  have hr : OMA.S_mo_390251.ReduciblePoly ((X - C (1:ℚ)) * (X + C 1)) := ⟨_, _, hu1, hu2, rfl⟩
  have hi := h _ hr
  have e : (X - C (1:ℚ)) * (X + C 1) + 1 = X * X := by
    have : (C (1:ℚ)) = 1 := by simp
    rw [this]; ring
  rw [e] at hi
  rcases hi.isUnit_or_isUnit rfl with hx | hx <;> exact not_isUnit_X hx
