import OMAStatements.S_mo_29586
open OMA.S_mo_29586
open Matrix
namespace OMAAux_S_mo_29586
open Matrix
theorem main_aux : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ), G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j : V, G.Reachable i j → x i = x j  := by
  intro V _ _ G _ x
  exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
end OMAAux_S_mo_29586

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by exact @OMAAux_S_mo_29586.main_aux
