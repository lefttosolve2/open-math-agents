import OMAStatements.S_mo_187176
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187176.main) := by
  intro h
  obtain ⟨A, tA, ⟨J, ⟨e⟩⟩, hA⟩ := h (Fin 0) ⟨Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
  have hJA : IsEmpty (J → A) := e.symm.toEquiv.isEmpty
  have hAe : IsEmpty A := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨a⟩ := hne
    exact hJA.false (fun _ => a)
  apply hA
  haveI : IsEmpty (Bool → A) := ⟨fun f => hAe.false (f true)⟩
  exact ⟨A, tA, Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
