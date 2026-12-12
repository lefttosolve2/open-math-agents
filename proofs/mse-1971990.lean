import OMAStatements.S_mse_1971990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1971990.main := by
  intro n A h
  have hle : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (A ^ 2).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [sq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (A ^ 2).mulVecLin
  unfold Matrix.rank at h
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
