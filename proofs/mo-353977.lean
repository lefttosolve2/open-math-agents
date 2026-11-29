import OMAStatements.S_mo_353977

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_353977.main := by
  intro lower upper
  let p0 : Polynomial ℂ := (X - C Complex.I) ^ 2
  let L : ℝ := lower 2 p0
  let U : ℝ := upper 2 p0
  let t : ℝ := max (1 - L) (U - 1) + 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, t; t, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1 + t, 0; 0, 1 - t]
  have hp : (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).charpoly = p0 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      zero_sub]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      A, B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      zero_add, mul_zero, add_zero]
    simp only [p0, map_mul, map_add, map_sub, map_one]
    ring_nf
    simp only [← map_pow, Complex.I_sq, map_neg, map_one]
    ring
  have hB : B.charpoly = (X - C (1 + t)) * (X - C (1 - t)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      zero_sub]
    simp [B]
  refine ⟨2, A, B, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro z hz
    rw [hp] at hz
    simp only [p0, Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hz
    have hzi : z = Complex.I := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    rw [hzi]
    norm_num
  · refine ⟨1 - t, ?_, ?_⟩
    · rw [hB]
      simp [Polynomial.IsRoot]
    · rw [hp]
      have ht : 1 - L < t := by
        have := le_max_left (1 - L) (U - 1)
        linarith
      linarith
  · refine ⟨1 + t, ?_, ?_⟩
    · rw [hB]
      simp [Polynomial.IsRoot]
    · rw [hp]
      have ht : U - 1 < t := by
        have := le_max_right (1 - L) (U - 1)
        linarith
      linarith
