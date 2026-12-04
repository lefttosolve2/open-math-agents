import OMAStatements.S_mo_172071
import Mathlib

-- Problem: mo-172071, explicit checks for P = X^2 - X and Q = X - 1, including discr P = 1
-- Upstream: formal-conjectures statements/mo-172071.lean:0 (declaration OMA.S_mo_172071.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hdeg : (OMA.S_mo_172071.P).degree = 2 := by
    unfold OMA.S_mo_172071.P
    rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_172071.P]
  · simp [OMA.S_mo_172071.P]
  · exact Polynomial.monic_X_sub_C 1
  · simp [OMA.S_mo_172071.Q]
  · simp [OMA.S_mo_172071.Q]
  · rw [Polynomial.discr_of_degree_eq_two hdeg]
    simp [OMA.S_mo_172071.P, Polynomial.coeff_X, Polynomial.coeff_X_pow]
