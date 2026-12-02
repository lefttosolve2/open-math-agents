import OMAStatements.S_mo_260424

-- Credit: @Oceanswave

/-!
With `C = !![10, 5; 10, 10]`, `B = Cᴴ * C = !![200, 150; 150, 125]`, and
`A = !![250, 195; 0, 10]`, the matrix `B` is positive semidefinite,
`B * B = Aᴴ * A`, and `(B 0 0).re = 200 < 250 = ‖A 0 0‖`.
-/

open Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![10, 5; 10, 10]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![200, 150; 150, 125]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![250, 195; 0, 10]
  have hB : B = Cᴴ * C := by
    ext i j
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [B, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
  refine ⟨A, B, ?_, ?_, 0, ?_⟩
  · rw [hB]
    exact Matrix.posSemidef_conjTranspose_mul_self C
  · ext i j
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
  · simp only [A, B, Matrix.of_apply, Matrix.cons_val_zero, Complex.re_ofNat, Complex.norm_ofNat]
    norm_num
