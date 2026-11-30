import OMAStatements.S_mo_311595

open OMA.S_mo_311595

private theorem diagonal_psd (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Matrix.PosSemidef (!![u, 0; 0, v] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hd : (!![u, 0; 0, v] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![u, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [hd, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · exact hu
  · exact hv

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  let s := Real.sqrt 3
  let d := -((s - 2) / (2 * (s + 2)))
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s < 2 := by nlinarith
  have hden : 0 < 2 * (s + 2) := by linarith
  have hd0 : 0 ≤ d := by
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  have hdhalf : d ≤ 1 / 2 := by
    dsimp [d]
    rw [← neg_div, div_le_iff₀ hden]
    linarith
  have hoff : ((s + 2) / 2) * d + 1 / 2 * ((s - 2) / 2) = 0 := by
    dsimp [d]
    field_simp [show s + 2 ≠ 0 by linarith]
    ring
  have htrace : A.trace = -1 := by norm_num [A, Matrix.trace_fin_two]
  have hdet : A.det = 1 / 4 := by
    simp only [A, Matrix.det_fin_two_of]
    change (-1 : ℝ) * 0 - (s + 2) / 2 * ((s - 2) / 2) = 1 / 4
    nlinarith
  refine ⟨htrace, ?_, diagonal_psd _ _ (by norm_num) hd0, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, htrace, hdet, map_neg, map_one,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, map_pow]
    have hc : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one]
    linear_combination -Polynomial.X * hc
  · have he : -(A * X + X * A.transpose) =
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
      change -(!![-1, (s + 2) / 2; (s - 2) / 2, 0] * !![1 / 2, 0; 0, d] +
        !![1 / 2, 0; 0, d] * (!![-1, (s + 2) / 2; (s - 2) / 2, 0]).transpose) = _
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.transpose_apply] <;>
        norm_num
      · linear_combination -hoff
      · linear_combination -hoff
    rw [he]
    exact diagonal_psd _ _ zero_le_one le_rfl
  · have he : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X =
        (!![0, 0; 0, 1 / 2 - d] : Matrix (Fin 2) (Fin 2) ℝ) := by
      change (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![1 / 2, 0; 0, d] = _
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
    rw [he]
    exact diagonal_psd _ _ le_rfl (sub_nonneg.mpr hdhalf)
  · norm_num [A, X, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
