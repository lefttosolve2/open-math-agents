import OMAStatements.S_mo_100844

open OMA.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  change (Matrix.transvection (0 : Fin 4) 1 t).det = 1 ∧
    pf (Matrix.transvection (0 : Fin 4) 1 t * skew a b c d e f *
      (Matrix.transvection (0 : Fin 4) 1 t).transpose) =
        pf (skew a b c d e f)
  constructor
  · simpa using
      (Matrix.det_transvection_of_ne (i := (0 : Fin 4)) (j := 1)
        (c := t) (by decide : (0 : Fin 4) ≠ 1))
  · simp [pf, skew, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transvection] <;> ring
