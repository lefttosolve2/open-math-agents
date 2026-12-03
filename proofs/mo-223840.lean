import OMAStatements.S_mo_223840

namespace OMA.P_mo_223840

theorem solution : type_of% @OMA.S_mo_223840.main := by
  intro n N ha M i j
  ext row col
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ k : Fin n, N i k row * N j col k
      = ∑ k : Fin n, N j col k * N i k row := Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = ∑ k : Fin n, N i j k * N k col row := (ha i j col row).symm

end OMA.P_mo_223840

theorem OMA.solution : type_of% @OMA.S_mo_223840.main :=
  OMA.P_mo_223840.solution
