import OMAStatements.S_mo_346962

open OMA.S_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hsym hS
  have hT : T * T = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hsquare : S * S = -1 := by
    rw [hS]
    calc
      (Q * T * P) * (Q * T * P) = Q * T * (P * Q) * T * P := by noncomm_ring
      _ = Q * (T * T) * P := by rw [hPQ]; simp [Matrix.mul_assoc]
      _ = -(Q * P) := by rw [hT]; simp
      _ = -1 := by rw [hQP]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hsquare
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hsym
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp at h01
  rw [h01] at h00
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]