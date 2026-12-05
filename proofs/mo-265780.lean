import OMAStatements.S_mo_265780

open OMA.S_mo_265780

namespace OMA.P_mo_265780

end OMA.P_mo_265780

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n hn
  rw [← Nat.map_div_right_divisors, Finset.card_map]
