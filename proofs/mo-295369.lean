import OMAStatements.S_mo_295369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  haveI : (uniformity Bool).IsCountablyGenerated := by
    have : uniformity Bool = Filter.principal SetRel.id := rfl
    rw [this]; infer_instance
  haveI : CompleteSpace Bool := by infer_instance
  letI : PseudoMetricSpace C(X, Bool) := UniformSpace.pseudoMetricSpace C(X, Bool)
  infer_instance
