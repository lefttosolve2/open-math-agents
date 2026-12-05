import OMAStatements.S_mo_451506
open OMA.S_mo_451506
namespace OMAAux_S_mo_451506

theorem main_aux : ∀ v : ℝ, (GenContFract.of v).Terminates ↔ ∃ q : ℚ, v = (q : ℝ)  := by
  intro v
  exact GenContFract.terminates_iff_rat v
end OMAAux_S_mo_451506

theorem OMA.solution : type_of% @OMA.S_mo_451506.main := by exact @OMAAux_S_mo_451506.main_aux
