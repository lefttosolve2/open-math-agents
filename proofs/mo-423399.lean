import OMAStatements.S_mo_423399

namespace OMA.P_mo_423399

open OMA.S_mo_423399

theorem solution : ∀ x h : ℝ, h ≠ 0 →
    ((x+h)^4-2*x^4+(x-h)^4)/h^2 = 12*x^2+(h^2/12)*24 := by
  intro x h hh
  field_simp [hh]
  ring

end OMA.P_mo_423399

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := OMA.P_mo_423399.solution
