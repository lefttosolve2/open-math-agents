import OMAStatements.S_mo_314096

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314096.main) := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0] with hAdef
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0] with hPdef
  have hnorm : A.transpose * A = A * A.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hAdef, Matrix.mul_apply, Fin.sum_univ_two]
  have hsym : (A + A.transpose).PosSemidef := by
    have hzero : A + A.transpose = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hAdef]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  have hPP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hPdef, Matrix.mul_apply, Fin.sum_univ_two]
  have hPT : P.transpose = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hPdef]
  have hpsd : (P * A + A.transpose * P).PosSemidef := h 2 A hnorm hsym P hPP hPT
  have hM : P * A + A.transpose * P = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hAdef, hPdef, Matrix.mul_apply, Fin.sum_univ_two]
  have hneg := hpsd.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
  simp only [hM, star_trivial] at hneg
  norm_num [dotProduct, mulVec, Fin.sum_univ_two] at hneg
