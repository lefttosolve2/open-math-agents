import OMAStatements.S_mo_402933

open Matrix

lemma psd_ones_aux : (!![1, 1, 1; 1, 1, 1; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]

lemma triangle_lower (x y z : ℝ) (h1 : x * x + y * y + z * z = 1)
    (h2 : x * x - y * y = 0) (h3 : y * y - z * z = 0) :
    -(1 / 3 : ℝ) ≤ x * y + y * z + z * x := by
  have hy : y * y = 1 / 3 := by nlinarith
  have hx : x * x = 1 / 3 := by nlinarith
  have hz : z * z = 1 / 3 := by nlinarith
  have hxy : x = y ∨ x = -y := by
    have : (x - y) * (x + y) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hyz : y = z ∨ y = -z := by
    have : (y - z) * (y + z) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hxy with h | h <;> rcases hyz with h' | h' <;> subst h <;> subst h' <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_402933.main := by
  refine ⟨!![0, 1, 1; 1, 0, 1; 1, 1, 0], !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 0, 0; 0, 1, 0; 0, 0, -1], ?_, ?_, ?_, -2 / 3, -1, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · constructor
    · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      refine ⟨![Real.sqrt 3 / 3, Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)], ?_, ?_, ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three]
        nlinarith
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        nlinarith
    · rintro c ⟨u, h1, h2, h3, rfl⟩
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2 h3 ⊢
      have := triangle_lower (u 0) (u 1) (u 2) h1 (by linarith) (by linarith)
      nlinarith
  · constructor
    · refine ⟨0, 0, ?_⟩
      have : (!![0, 1, 1; 1, 0, 1; 1, 1, 0] + (0 : ℝ) • !![1, 0, 0; 0, -1, 0; 0, 0, 0] +
          (0 : ℝ) • !![0, 0, 0; 0, 1, 0; 0, 0, -1] - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
          !![1, 1, 1; 1, 1, 1; 1, 1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [this]
      exact psd_ones_aux
    · rintro l ⟨t₁, t₂, h⟩
      have h01 := h.dotProduct_mulVec_nonneg ![1, -1, 0]
      have h12 := h.dotProduct_mulVec_nonneg ![0, 1, -1]
      have h02 := h.dotProduct_mulVec_nonneg ![1, 0, -1]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h01 h12 h02
      linarith
  · norm_num
