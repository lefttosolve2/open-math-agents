import OMAStatements.S_mo_186500

namespace OMA.P_mo_186500

open OMA.S_mo_186500

theorem solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · simp [A, Matrix.det_fin_two]
  · simp [B, Matrix.det_fin_two]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [B] at h00
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

end OMA.P_mo_186500

theorem OMA.solution : type_of% @OMA.S_mo_186500.main :=
  OMA.P_mo_186500.solution
