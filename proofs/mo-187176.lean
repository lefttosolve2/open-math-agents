import OMAStatements.S_mo_187176
import Mathlib

private def emptySquare (X : Type) [TopologicalSpace X] [IsEmpty X] : X ≃ₜ (Bool → X) := by
  letI : IsEmpty (Bool → X) := ⟨fun f => isEmptyElim (f false)⟩
  exact ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187176.main) := by
  intro h
  obtain ⟨A, tA, ⟨J, ⟨e⟩⟩, hA⟩ := h Empty ⟨Bool, inferInstance, ⟨emptySquare Empty⟩⟩
  letI : IsEmpty A := ⟨fun a => (e.symm (fun _ => a)).elim⟩
  exact hA ⟨A, tA, Bool, inferInstance, ⟨emptySquare A⟩⟩
