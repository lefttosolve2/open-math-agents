import OMAStatements.S_mse_1953843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1953843.main := by
  intro a b c d
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![-1, 3, -3, 1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
