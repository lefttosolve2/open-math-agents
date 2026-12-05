import OMAStatements.S_mo_86884
import Mathlib
open OMA.S_mo_86884
namespace OMAAux_S_mo_86884

theorem main_aux :
    (∃ k, loses k 2 {1, 2, 4} {1, 3} = true) ∧ (∃ k, wins k 3 {1, 2, 4} {1, 2} = true)  := by
  constructor
  · exact ⟨6, by decide⟩
  · exact ⟨6, by decide⟩
end OMAAux_S_mo_86884

theorem OMA.solution : type_of% @OMA.S_mo_86884.main := by exact @OMAAux_S_mo_86884.main_aux
