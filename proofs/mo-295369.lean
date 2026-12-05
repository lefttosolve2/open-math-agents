import OMAStatements.S_mo_295369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  have h1 : CompleteSpace Bool := inferInstance
  have h2 : (uniformity Bool).IsCountablyGenerated := by
    rw [DiscreteUniformity.eq_principal_setRelId]
    exact Filter.isCountablyGenerated_principal _
  have h3 : CompleteSpace C(X, Bool) := inferInstance
  have h4 : (uniformity C(X, Bool)).IsCountablyGenerated := inferInstance
  have h5 : TopologicalSpace.IsCompletelyPseudoMetrizableSpace C(X, Bool) := inferInstance
  infer_instance
