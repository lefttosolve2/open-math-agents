import OMAStatements.S_mo_223444
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨(v.smulTower u).reindex (Equiv.prodComm κ ι), fun i j => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Module.Basis.smulTower_apply, Algebra.smul_def, Algebra.commutes]
