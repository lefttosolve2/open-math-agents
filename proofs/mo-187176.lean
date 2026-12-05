import OMAStatements.S_mo_187176
open OMA.S_mo_187176
namespace OMAAux_S_mo_187176

theorem main_aux : ¬ (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∃ I : Type, Nontrivial I ∧ Nonempty (X ≃ₜ (I → X))) →
        ∃ A : Type, ∃ (_ : TopologicalSpace A),
          (∃ J : Type, Nonempty (X ≃ₜ (J → A))) ∧
          ¬ (∃ B : Type, ∃ (_ : TopologicalSpace B),
              ∃ K : Type, Nontrivial K ∧ Nonempty (A ≃ₜ (K → B)))) := by
  intro h
  have he : IsEmpty (Bool → Empty) := ⟨fun f => (f true).elim⟩
  obtain ⟨A, tA, ⟨J, ⟨e⟩⟩, hno⟩ := h Empty ⟨Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
  apply hno
  have hA : IsEmpty (J → A) := ⟨fun f => (e.symm f).elim⟩
  have : IsEmpty A := ⟨fun a => hA.false (fun _ => a)⟩
  refine ⟨A, tA, Bool, inferInstance, ⟨?_⟩⟩
  have : IsEmpty (Bool → A) := ⟨fun f => IsEmpty.false (f true)⟩
  exact Homeomorph.empty
end OMAAux_S_mo_187176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187176.main) := by exact @OMAAux_S_mo_187176.main_aux
