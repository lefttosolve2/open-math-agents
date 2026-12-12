import OMAStatements.S_mo_311595

-- Credit: @Oceanswave
/-! Direct proof of `mo-311595`: verifies `A.trace = -1`, `A.det = 1/4` (giving
`A.charpoly = (X + 1/2)^2`), computes `A * X` explicitly to get `(A * X).trace = -1/2` and
`-(A X + X Aᵀ) = diag(1, 0)`, and certifies all three PSD matrices via `Matrix.PosSemidef.diagonal`. -/

open OMA.S_mo_311595

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hpos : 0 < Real.sqrt 3 + 2 := by linarith [Real.sqrt_nonneg 3]
  have htrA : A.trace = -1 := by norm_num [A, Matrix.trace]
  have hdetA : A.det = 1 / 4 := by
    rw [Matrix.det_fin_two]; change (-1) * 0 - (Real.sqrt 3 + 2) / 2 * ((Real.sqrt 3 - 2) / 2) = 1 / 4
    linear_combination -hs3 / 4
  have hchar : A.charpoly = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
    rw [Matrix.charpoly_fin_two, htrA, hdetA]
    have hc1 : Polynomial.C (-1 : ℝ) = -(1 : Polynomial ℝ) := by rw [map_neg, map_one]
    have hc2 : Polynomial.C (1 / 4 : ℝ) = Polynomial.C (1 / 2 : ℝ) ^ 2 := by
      rw [← map_pow]; congr 1; norm_num
    have hc3 : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← Polynomial.C_ofNat 2, ← map_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, map_one]
    linear_combination hc2 - hc1 * Polynomial.X - hc3 * Polynomial.X
  have hAX : A * X = !![-1 / 2, -((Real.sqrt 3 - 2) / 4); (Real.sqrt 3 - 2) / 4, 0] := by
    ext i j; fin_cases i <;> fin_cases j
    · norm_num [A, X, Matrix.mul_apply]
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      change (-1) * 0 + (Real.sqrt 3 + 2) / 2 * -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) =
        -((Real.sqrt 3 - 2) / 4)
      rw [mul_zero, zero_add, mul_neg, div_mul_div_comm,
        show 2 * (2 * (Real.sqrt 3 + 2)) = (Real.sqrt 3 + 2) * 4 by ring,
        mul_div_mul_left _ _ hpos.ne']
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      dsimp [A, X]
      ring
    · norm_num [A, X, Matrix.mul_apply]
  have hX : X = Matrix.diagonal ![1 / 2, -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2)))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hXt : X.transpose = X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hL : -(A * X + X * A.transpose) = Matrix.diagonal ![1, 0] := by
    rw [show X * A.transpose = (A * X).transpose by rw [Matrix.transpose_mul, hXt], hAX]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hI : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X =
      Matrix.diagonal ![0, 1 / 2 + (Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  refine ⟨htrA, hchar, ?_, ?_, ?_, by rw [hAX]; norm_num [Matrix.trace]⟩
  · rw [hX]
    refine Matrix.PosSemidef.diagonal (Fin.forall_fin_two.2 ⟨by norm_num, ?_⟩)
    change 0 ≤ -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2)))
    rw [← neg_div]; exact div_nonneg (by linarith) (by linarith)
  · rw [hL]; exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
  · rw [hI]
    refine Matrix.PosSemidef.diagonal (Fin.forall_fin_two.2 ⟨by norm_num, ?_⟩)
    change 0 ≤ 1 / 2 + (Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))
    exact nonneg_of_mul_nonneg_left
      (by rw [add_mul, div_mul_cancel₀ _ (by linarith)]; linarith [Real.sqrt_nonneg 3])
      (by linarith : 0 < 2 * (Real.sqrt 3 + 2))
