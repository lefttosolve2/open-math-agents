import OMAStatements.S_mo_172189
open OMA.S_mo_172189
namespace OMAAux_S_mo_172189

theorem main_aux : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (g : E →ₗ[ℝ] F),
    IsClosed (g.graph : Set (E × F)) → Continuous g  := by
  intro E F _ _ _ _ _ _ g h
  exact g.continuous_of_isClosed_graph h
end OMAAux_S_mo_172189

theorem OMA.solution : type_of% @OMA.S_mo_172189.main := by exact @OMAAux_S_mo_172189.main_aux
