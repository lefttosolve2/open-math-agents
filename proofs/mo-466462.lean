import OMAStatements.S_mo_466462

open OMA.S_mo_466462

namespace OMA.P_mo_466462

end OMA.P_mo_466462

theorem OMA.solution : type_of% @OMA.S_mo_466462.main := by
  intro n
  exact primorial_le_four_pow n
