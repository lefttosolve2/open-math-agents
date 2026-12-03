import OMAStatements.S_mo_446424

namespace OMA.P_mo_446424
open OMA.S_mo_446424

theorem solution : (Finset.Icc 1 100 |>.filter
    (fun x : ℕ => x^2 % 101 ∈ Finset.Icc 1 4)) =
      ({1, 2, 99, 100} : Finset ℕ) := by
  decide

end OMA.P_mo_446424

theorem OMA.solution : type_of% @OMA.S_mo_446424.main := OMA.P_mo_446424.solution
