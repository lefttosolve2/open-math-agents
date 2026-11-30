import OMAStatements.S_mo_243099

open Matrix OMA.S_mo_243099

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  let D : Mat := !![1, 0; 0, -1]
  let A : Mat := !![-1, 0; 0, 1]
  let X : Mat := !![0, 1; 1, 0]
  have hX : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : IsUnit X.det := by
    apply isUnit_iff_ne_zero.mpr
    norm_num [X, Matrix.det_fin_two]
  have hinv : X⁻¹ = X := by
    calc
      X⁻¹ = X⁻¹ * (X * X) := by rw [hX, mul_one]
      _ = X := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
  refine ⟨D, A, X, ?_, ?_, hdet, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [D]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, A, X, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨H, h⟩
    have he := congrArg (fun m : Mat => m 0 0) h
    have hentry : (D * H * A) 0 0 = -H 0 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [D, A]
    have hrhs : (D * A) 0 0 = -1 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [D, A]
    simp only [inv_one, one_mul, mul_one, Matrix.sub_apply, Matrix.neg_apply,
      hentry, hrhs] at he
    norm_num at he
