import OMAStatements.S_mo_208158

theorem OMA.solution : type_of% @OMA.S_mo_208158.main := by
  intro a b x₀ y₀ z₀ hb ha hne hzero
  have hz0 : z₀ ≠ 0 := by
    intro hz
    rw [hz] at hzero
    have hx0 : x₀ = 0 := by
      by_contra hx
      have : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y₀]
    have hy0 : y₀ = 0 := by
      by_contra hy
      have : 0 < y₀ ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x₀]
    exact hne ⟨hx0, hy0, hz⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hab : 0 < a * b := by nlinarith
    have hz2 : 0 < z₀ ^ 2 := sq_pos_of_ne_zero hz0
    exact neg_ne_zero.mpr (mul_ne_zero hab.ne' hz2.ne')
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.vecHead]
    have hdet :
        -(a * b) * (a * x₀) * (a * b * x₀) * z₀ - -(a * b) * (a * x₀) * 0 * (b * y₀) -
        -(a * b) * (b * y₀) * -(a * b * y₀) * z₀ + -(a * b) * (b * y₀) * 0 * (a * x₀) +
        a * b * z₀ * -(a * b * y₀) * (b * y₀) - a * b * z₀ * (a * b * x₀) * (a * x₀) =
        -2 * (a * b) ^ 2 * z₀ ^ 3 := by
      linear_combination -(2 * (a * b) ^ 2 * z₀) * hzero
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero ha0 hb0)))
      (pow_ne_zero 3 hz0)
  · intro x y z
    simp only [OMA.S_mo_208158.f₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.vecHead]
    linear_combination (a * b * (a * x ^ 2 + b * y ^ 2)) * hzero
