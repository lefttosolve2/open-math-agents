import OMAStatements.S_mo_304872
import Mathlib

/-! Hall's marriage theorem, from Mathlib's
`Finset.all_card_le_biUnion_card_iff_exists_injective`. -/

theorem OMA.solution : type_of% @OMA.S_mo_304872.main := by
  intro ι α _ _ t h
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 h
