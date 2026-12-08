import OMAStatements.S_mse_52717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_52717.main := by
  refine ⟨⟨!![1, 2; 1, -2], ?_, ?_⟩, fun n A h => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h01 := h 0 1 (by decide)
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01
  · first
      | exact mul_eq_one_comm.mp h
      | exact Matrix.mul_eq_one_comm.mp h
      | (rw [← Matrix.inv_eq_left_inv h]
         exact Matrix.mul_nonsing_inv A (Matrix.isUnit_det_of_left_inverse h))
