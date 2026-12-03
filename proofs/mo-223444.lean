import OMAStatements.S_mo_223444

namespace OMA.P_mo_223444
open OMA.S_mo_223444

theorem solution : ∀ (W V U : Type*) [CommRing W] [CommRing V] [Ring U]
    [Algebra W V] [Algebra V U] [Algebra W U] [IsScalarTower W V U]
    (ι κ : Type*) (u : Module.Basis ι V U) (v : Module.Basis κ W V),
    ∃ b : Module.Basis (ι × κ) W U, ∀ i j, b (i, j) = u i * algebraMap V U (v j) := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨(v.smulTower u).reindex (Equiv.prodComm κ ι), fun i j => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Module.Basis.smulTower_apply, Algebra.smul_def, Algebra.commutes]

end OMA.P_mo_223444

theorem OMA.solution : type_of% @OMA.S_mo_223444.main := OMA.P_mo_223444.solution
