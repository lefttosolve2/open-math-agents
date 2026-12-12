import OMAStatements.S_mo_291012
import Mathlib

open OMA.S_mo_291012

namespace OMA.S_mo_291012.Aux

instance decGrid : DecidableRel (gridSetoid 2 3 2).r := fun f g => by
  unfold gridSetoid; simp only; infer_instance

theorem card13 : Fintype.card (Quotient (gridSetoid 2 3 2)) = 13 := by
  decide +kernel

end OMA.S_mo_291012.Aux

theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  refine ⟨?_, by norm_num⟩
  rw [Nat.card_eq_fintype_card]
  exact OMA.S_mo_291012.Aux.card13
