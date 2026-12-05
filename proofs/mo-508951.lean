import OMAStatements.S_mo_508951
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_508951.main := by
  intro X Y _ _ _ _ _ _ U V hU hV e he hi
  let P : AbstractCompletion U := ⟨X, (↑), _, ‹_›, inferInstance, ⟨rfl⟩, hU.denseRange_val⟩
  let Q : AbstractCompletion V := ⟨Y, (↑), _, ‹_›, inferInstance, ⟨rfl⟩, hV.denseRange_val⟩
  let E : U ≃ᵤ V := ⟨e.toEquiv, he, hi⟩
  refine ⟨(P.mapEquiv Q E).toHomeomorph.subtype fun x => not_congr ⟨fun hx => ?_, fun hy => ?_⟩⟩
  · exact (P.mapEquiv_coe Q E ⟨x, hx⟩).symm ▸ (E _).2
  · have := Q.mapEquiv_coe P E.symm ⟨_, hy⟩
    exact (((P.mapEquiv Q E).symm_apply_apply x).symm.trans this) ▸ (E.symm _).2
