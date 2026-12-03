import OMAStatements.S_mo_217830

namespace OMA.P_mo_217830

theorem solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-A).det := by
    rw [← Matrix.det_transpose, h]
  rw [Matrix.det_neg, Fintype.card_fin] at h1
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hodd] at h1
  linarith

end OMA.P_mo_217830

theorem OMA.solution : type_of% @OMA.S_mo_217830.main :=
  OMA.P_mo_217830.solution
