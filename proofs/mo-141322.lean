import OMAStatements.S_mo_141322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 3000000 in
      intro a x
      constructor
      · simp [Matrix.det_fin_three, OMA.S_mo_141322.M, OMA.S_mo_141322.w,
          Matrix.scalar_apply]
        ring
      · rw [Matrix.det_succ_row_zero]
        simp [Fin.sum_univ_succ, Matrix.det_fin_three,
          OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succAbove]
        ring
