import OMAStatements.S_mo_440002

namespace OMA.P_mo_440002

open OMA.S_mo_440002

theorem solution :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    a^3 = 1 ∧ t^2 = 1 ∧ t*a*t⁻¹ = a⁻¹ ∧ a ≠ a⁻¹ := by
  decide

end OMA.P_mo_440002

theorem OMA.solution : type_of% @OMA.S_mo_440002.main := OMA.P_mo_440002.solution
