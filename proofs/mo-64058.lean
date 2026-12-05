import OMAStatements.S_mo_64058
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_64058.main := fun K V I _ _ _ _ B S k h => by
  have h1 : ∀ i, ∃ u : Finset V, S i ⊆ u ∧ u ⊆ B i ∧ u.card = k i := fun i =>
    Finset.exists_subsuperset_card_eq (h i).1 (h i).2.1 (h i).2.2
  choose T hT using h1
  exact ⟨T, hT, Submodule.span_mono
    (Set.iUnion_mono (fun i => Finset.coe_subset.mpr (hT i).1))⟩
