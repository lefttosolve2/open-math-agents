import OMAStatements.S_mo_99173

-- Problem: mo-99173, the norm of 1 ⊗ c in the base change E ⊗ L is the norm of c
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: left multiplication by 1 ⊗ c is the base change of left multiplication by c,
-- and determinants commute with base change.

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_99173.main := by
  intro F L E _ _ _ _ _ _ _ c
  first
    | rw [Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange,
        Algebra.norm_apply]
    | (rw [Algebra.norm_apply, Algebra.norm_apply, ← Algebra.baseChange_lmul]
       exact LinearMap.det_baseChange _)
