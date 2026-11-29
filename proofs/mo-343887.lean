import OMAStatements.S_mo_343887
import Mathlib

open OMA.S_mo_343887

open MeasureTheory ProbabilityTheory in
/-- Transport the conditioning through f (Mathlib condDistrib_map), then push the conditional law
of the identity forward by f (Mathlib condDistrib_comp); both are instances of the a.e.
uniqueness of disintegrations. -/
theorem OMA.solution : type_of% @OMA.S_mo_343887.main := by
  intro α β γ _ _ _ _ _ _ _ μ _ f h hf hh
  have h1 := condDistrib_map (ν := μ) (X := h) (Y := (id : β → β)) (f := f)
    hh.aemeasurable aemeasurable_id hf.aemeasurable
  have h2 := condDistrib_comp (μ := μ) (mβ := inferInstance) (h ∘ f) (Y := (id : α → α)) aemeasurable_id hf
  exact h1.trans h2
