import FormalConjectures.WrittenOnTheWallII.Test

/-! Compute the six-cycle spectrum directly from its adjacency matrix. -/

open Polynomial Matrix SimpleGraph WrittenOnTheWallII.Test

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  have h : (C6.adjMatrix ℝ).charpoly =
      (({2, -2, 1, 1, -1, -1} : Multiset ℝ).map (X - C ·)).prod := by
    simp [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Matrix.charmatrix_apply, Fin.succAbove, map_ofNat, adjMatrix_apply, cycleGraph_adj, C6]
    norm_num [Fin.ext_iff, Fin.val_neg']
    ring
  unfold cvetkovic
  rw [h, roots_multiset_prod_X_sub_C]
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
