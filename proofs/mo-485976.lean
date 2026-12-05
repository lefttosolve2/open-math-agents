import OMAStatements.S_mo_485976
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_485976.main := by
  intro k G _ _ _ h
  haveI : NeZero (Nat.card G : k) := ⟨h⟩
  exact (inferInstance : IsSemisimpleModule (MonoidAlgebra k G) (MonoidAlgebra k G))
