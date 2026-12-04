import OMAStatements.S_mo_64058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := by
  intro K V I _ _ _ _ B S k h
  choose T hT using fun i => Finset.exists_subsuperset_card_eq (h i).1 (h i).2.1 (h i).2.2
  refine ⟨T, hT, ?_⟩
  exact Submodule.span_mono (Set.iUnion_mono (fun i => Finset.coe_subset.mpr (hT i).1))
