import OMAStatements.S_mo_223444
import Mathlib

-- Problem: Basis of a tower of algebras
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The products of the two bases form a basis (Mathlib's tower basis, with the index pair swapped);
-- scalars from V are central in U.

theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨(v.smulTower u).reindex (Equiv.prodComm κ ι), ?_⟩
  intro i j
  simp [Algebra.smul_def, Algebra.commutes]
