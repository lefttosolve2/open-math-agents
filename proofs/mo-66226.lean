import OMAStatements.S_mo_66226
open OMA.S_mo_66226
namespace OMAAux_S_mo_66226

theorem main_aux : ∀ c : Fin 6 → ZMod 2, ∃ x : Fin 3 → ZMod 2,
    x ≠ 0 ∧ evalQuad c x = 0  := by
  unfold OMA.S_mo_66226.evalQuad
  decide
end OMAAux_S_mo_66226

theorem OMA.solution : type_of% @OMA.S_mo_66226.main := by exact @OMAAux_S_mo_66226.main_aux
