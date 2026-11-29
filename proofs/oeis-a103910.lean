import OMAStatements.S_oeis_a103910

open OMA.S_oeis_a103910 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103910.main) := fun h => by
  have := h.2 2 1 (by norm_num) le_rfl
  rw [T, dif_pos (by omega), T, dif_pos (by omega),
    inv_eq_right_inv (B := !![1, 0, 0; -1, 1, 0; 0, -1, 1]), inv_eq_right_inv (B := !![1])] at this
  · norm_num [fibonomial, Finset.prod_range_succ] at this
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [fibMatrix, fibonomial, mul_apply, Fin.sum_univ_three, Finset.prod_range_succ]
