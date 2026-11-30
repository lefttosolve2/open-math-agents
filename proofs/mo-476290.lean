import OMAStatements.S_mo_476290
import Mathlib

-- In a groupoid every morphism is an isomorphism, so the unit and counit of an adjunction
-- between groupoids are isomorphisms and the adjunction is an equivalence.

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_476290.main := by
  intro C _ D _ F
  refine ⟨⟨fun ⟨G, ⟨adj⟩⟩ => ?_, fun h => ⟨F.inv, ⟨F.asEquivalence.symm.toAdjunction⟩⟩⟩,
    ⟨fun ⟨G, ⟨adj⟩⟩ => ?_, fun h => ⟨F.inv, ⟨F.asEquivalence.toAdjunction⟩⟩⟩⟩
  · exact (adj.toEquivalence).isEquivalence_inverse
  · exact (adj.toEquivalence).isEquivalence_functor
