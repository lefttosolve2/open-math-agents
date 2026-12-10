import OMAStatements.S_mo_346962
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hS hSE
  have hT : OMA.S_mo_346962.T * OMA.S_mo_346962.T = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_346962.T, Matrix.mul_apply, Fin.sum_univ_two]
  have hSS : S * S = -1 := by
    have : S * S = Q * (OMA.S_mo_346962.T * OMA.S_mo_346962.T) * P := by
      conv_lhs => rw [hSE]
      calc Q * OMA.S_mo_346962.T * P * (Q * OMA.S_mo_346962.T * P)
          = Q * OMA.S_mo_346962.T * (P * Q) * OMA.S_mo_346962.T * P := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPQ]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [this, hT]; simp [hQP]
  have h00 := congrFun (congrFun hSS 0) 0
  have h01 : S 0 1 = S 1 0 := by
    have := congrFun (congrFun hS 0) 1
    simpa using this.symm
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  rw [← h01] at h00; nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
