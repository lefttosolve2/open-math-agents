import OMAStatements.S_mo_347840

open Set

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  intro A B X _ _ _ _ f s hs
  let F (g : C(B, X)) : C(A, X) := g.comp f
  let R (g : C(A, X)) : C(B, X) := g.comp s
  have hF : Continuous F := ContinuousMap.continuous_precomp f
  have hR : Continuous R := ContinuousMap.continuous_precomp s
  have hRF : Function.LeftInverse R F := by
    intro g
    ext x
    exact congrArg g (hs x)
  have hrange : range F = {g | F (R g) = g} := by
    ext g
    constructor
    · rintro ⟨g, rfl⟩
      exact congrArg F (hRF g)
    · intro hg
      exact ⟨R g, hg⟩
  have hclosed : IsClosed (range F) := by
    rw [hrange]
    exact isClosed_eq (hF.comp hR) continuous_id
  exact (show Topology.IsClosedEmbedding F from ⟨hRF.isEmbedding hR hF, hclosed⟩).isProperMap
