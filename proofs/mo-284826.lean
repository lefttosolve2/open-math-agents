import OMAStatements.S_mo_284826

open OMA.S_mo_284826 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_284826.main := by
  intro a b c
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, scalarThreeBlock, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.isValue]
  simp only [show (0 : Fin 3) ≠ 1 from by decide, show (0 : Fin 3) ≠ 2 from by decide,
    show (1 : Fin 3) ≠ 0 from by decide, show (1 : Fin 3) ≠ 2 from by decide,
    show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide,
    if_true, if_false, map_zero, sub_zero, zero_sub]
  simp only [Matrix.vecHead, map_zero, zero_mul, mul_zero, sub_zero, zero_sub]
  simp only [map_mul, map_add]
  ring
