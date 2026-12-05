import OMAStatements.S_mse_331328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_331328.main := by
  intro h
  have hA := h (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ?_
  · have h01 := congrFun (congrFun hA 0) 1
    simp at h01
  · intro x
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
