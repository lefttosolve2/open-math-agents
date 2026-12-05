import OMAStatements.S_mo_423399
open OMA.S_mo_423399
namespace OMAAux_S_mo_423399

theorem main_aux : ∀ x h : ℝ, h ≠ 0 →
    ((x+h)^4-2*x^4+(x-h)^4)/h^2 = 12*x^2+(h^2/12)*24  := by
  intro x h hh
  field_simp
  ring
end OMAAux_S_mo_423399

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := by exact @OMAAux_S_mo_423399.main_aux
