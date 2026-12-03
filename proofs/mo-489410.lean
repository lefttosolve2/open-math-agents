import OMAStatements.S_mo_489410

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  have hPQ : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hQP : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hE1 : (Matrix.single 0 0 (1:ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
  have hE2 : (Matrix.single 1 1 (1:ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
  have h12 : Matrix.diagonal ![(1:ℂ), 0] * Matrix.diagonal ![0, 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun ψ H => ?_, fun π H => ?_⟩
  · have h1 : ψ (Matrix.diagonal ![1, 0]) = 1 := H 1 0
    have h2 : ψ (Matrix.diagonal ![0, 1]) = 0 := H 0 1
    rw [← hPQ, map_mul] at h1
    rw [← hQP, map_mul, mul_comm, h1] at h2
    exact one_ne_zero h2
  · have h1 : π (Matrix.diagonal ![1, 0]) = 1 := by rw [← hE1]; exact H 1
    have h2 : π (Matrix.diagonal ![0, 1]) = 1 := by
      rw [← hQP, map_mul, mul_comm, ← map_mul, hPQ, h1]
    have h3 := congrArg π h12
    rw [map_mul, h1, h2, map_zero] at h3
    norm_num at h3
