import OMAStatements.S_mo_351608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Y, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] at h00
    norm_num at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] at h00
    norm_num at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.Y, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] at h00
    norm_num at h00
