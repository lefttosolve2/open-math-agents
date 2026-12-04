import OMAStatements.S_mo_351608
import Mathlib

-- Problem: Partitioning the set of Pauli words into abelian subgroups
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Compare one entry of each pair of products.

open OMA.S_mo_351608 in
theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h1
    exact Complex.I_ne_zero (by linear_combination (1 / 2 : ℂ) * h1)
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    norm_num [X, Z, Matrix.mul_apply, Fin.sum_univ_two] at h1
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    simp [Y, Z, Matrix.mul_apply, Fin.sum_univ_two] at h1
    exact Complex.I_ne_zero (by linear_combination (1 / 2 : ℂ) * h1)
