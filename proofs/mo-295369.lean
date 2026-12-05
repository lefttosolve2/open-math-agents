import OMAStatements.S_mo_295369

open TopologicalSpace
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  letI : UniformSpace Bool := ⊥
  letI : DiscreteUniformity Bool := inferInstance
  letI : CompleteSpace Bool := inferInstance
  letI : (uniformity Bool).IsCountablyGenerated := by
    rw [DiscreteUniformity.eq_principal_setRelId Bool]
    infer_instance
  haveI : IsCompletelyMetrizableSpace C(X, Bool) := inferInstance
  infer_instance
