import OMAStatements.S_mo_172071
import Mathlib

open OMA.S_mo_172071

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hdeg : (P).degree = 2 := by
    unfold P; compute_degree!
  refine ⟨by simp [P], by simp [P], ?_, ?_, ?_, ?_⟩
  · unfold Q; simpa using monic_X_sub_C (1 : ℚ)
  · simp [Q]
  · simp [Q]
  · rw [discr_of_degree_eq_two hdeg]
    simp [P, coeff_X, coeff_one]
