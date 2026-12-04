import OMAStatements.S_mo_317257

-- Problem: sl2 commutator identities
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open OMA.S_mo_317257 in
theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> simp [L, Λ, H] <;> norm_num
