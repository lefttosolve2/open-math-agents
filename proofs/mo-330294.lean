import OMAStatements.S_mo_330294

-- Problem: minimization of ‖A B A⁻¹ - C‖ (MathOverflow 330294)
-- Credit: @yhay81
-- A = diag(δ, 1) gives A B A⁻¹ = [[1, δ], [0, 1]]; A B A⁻¹ = 1 forces B = 1.

open OMA.S_mo_330294

theorem OMA.solution : type_of% @OMA.S_mo_330294.main := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · set δ : ℂ := ((ε / 2 : ℝ) : ℂ) with hδ
    have hδ0 : δ ≠ 0 := by
      rw [hδ]; exact_mod_cast (by positivity : (ε / 2 : ℝ) ≠ 0)
    refine ⟨!![δ, 0; 0, 1], ?_, ?_⟩
    · simp [Matrix.det_fin_two, hδ0]
    · have hinv : (!![δ, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![δ⁻¹, 0; 0, 1] := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i <;> fin_cases j <;> simp [hδ0]
      rw [hinv]
      intro i j
      have hn : ‖δ‖ < ε := by
        rw [hδ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
      fin_cases i <;> fin_cases j <;>
        simp [B, hδ0, hε, hn]
  · rintro ⟨A, hA, h⟩
    have hB : B = 1 := by
      have e : A⁻¹ * (A * B * A⁻¹) * A = B := by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
      rw [h, Matrix.mul_one, Matrix.nonsing_inv_mul _ hA] at e
      exact e.symm
    have := congrFun (congrFun hB 0) 1
    simp [B] at this
