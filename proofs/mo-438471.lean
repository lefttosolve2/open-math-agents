import OMAStatements.S_mo_438471

namespace OMA.P_mo_438471

open OMA.S_mo_438471

theorem solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨fun A hA => ?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · have h00 : A 0 0 = 0 := by
      have h := congrFun (congrFun hA 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have h11 : A 1 1 = 0 := by
      have h := congrFun (congrFun hA 1) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have h10 : A 1 0 = -A 0 1 := by
      have h := congrFun (congrFun hA 0) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, h00, h11, h10]
    · simp only [Matrix.det_fin_two, h00, h11, h10]
      ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq, ne_iff_lt_or_gt, or_comm]

end OMA.P_mo_438471

theorem OMA.solution : type_of% @OMA.S_mo_438471.main :=
  OMA.P_mo_438471.solution
