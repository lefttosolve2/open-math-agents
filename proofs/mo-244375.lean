import OMAStatements.S_mo_244375

open OMA.S_mo_244375

namespace OMA.P_mo_244375

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

abbrev G : Type := Multiplicative (ZMod 2)

theorem decomp : HasConnectedDecompositions (Action FintypeCat.{0} G) := by
  intro X
  obtain ⟨ι, f, g, hl, hc, hf⟩ := has_decomp_connected_components X
  exact ⟨ι, hf, f, g, ⟨hl⟩, hc⟩

end OMA.P_mo_244375

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory in
theorem OMA.solution : type_of% @OMA.S_mo_244375.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _ _ F _ _ _ _
    exact finitaryExtensive_of_preserves_and_reflects_isomorphism (F ⋙ FintypeCat.incl)
  · refine ⟨Action FintypeCat.{0} OMA.P_mo_244375.G, inferInstance, inferInstance, inferInstance,
      Action.forget FintypeCat OMA.P_mo_244375.G, inferInstance, inferInstance, inferInstance,
      Action.FintypeCat.ofMulAction OMA.P_mo_244375.G (FintypeCat.of OMA.P_mo_244375.G),
      OMA.P_mo_244375.decomp, ?_, ?_⟩
    · haveI : Nonempty (FintypeCat.of OMA.P_mo_244375.G) := ⟨(1 : OMA.P_mo_244375.G)⟩
      exact FintypeCat.Action.isConnected_of_transitive OMA.P_mo_244375.G
        (FintypeCat.of OMA.P_mo_244375.G)
    · change 1 < Nat.card OMA.P_mo_244375.G
      simp [OMA.P_mo_244375.G]
