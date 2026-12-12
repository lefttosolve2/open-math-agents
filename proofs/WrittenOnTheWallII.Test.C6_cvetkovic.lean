import FormalConjectures.WrittenOnTheWallII.Test

/-! Short proof of `C6_cvetkovic` via direct characteristic polynomial expansion. -/

open Polynomial SimpleGraph Matrix Multiset

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  rw [cvetkovic, show charpoly _ = ((ofList [(2 : ℝ), -2, 1, 1, -1, -1]).map (X - C ·)).prod by
    have e : ∀ i : Fin 6, -i = 1 ↔ i = 5 := by decide
    simp [charpoly, charmatrix, det_succ_row_zero, cycleGraph_adj, e,
      Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
    ring, roots_multiset_prod_X_sub_C]
  norm_num
