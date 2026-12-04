import OMAStatements.S_mo_438524
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain

-- Credit: @AgenticEdge-CA
theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic (ZMod p)ˣ :=
    isCyclic_of_injective_ringHom (Units.coeHom (ZMod p)) Units.val_injective
  exact IsCyclic.exists_generator
