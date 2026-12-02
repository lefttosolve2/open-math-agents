import OMAStatements.S_mo_91373
import Mathlib

/-!
Hall's marriage theorem in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_91373.main := by
  exact fun _ _ _ _ t h => (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 h
