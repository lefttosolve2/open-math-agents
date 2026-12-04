import OMAStatements.S_mo_418902

open OMA.S_mo_418902

namespace OMA.P_mo_418902
end OMA.P_mo_418902

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  constructor
  · intro h W _ hW
    exact h W hW
  · intro h W hW
    exact h W W.closed_of_finiteDimensional hW
