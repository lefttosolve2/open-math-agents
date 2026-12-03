import OMAStatements.S_mo_29586
import Mathlib

namespace OMA.P_mo_29586

open Matrix

theorem solution :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x : V → ℝ), G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j : V, G.Reachable i j → x i = x j :=
  fun _ _ _ G _ _ => G.lapMatrix_mulVec_eq_zero_iff_forall_reachable

end OMA.P_mo_29586

theorem OMA.solution : type_of% @OMA.S_mo_29586.main :=
  OMA.P_mo_29586.solution
