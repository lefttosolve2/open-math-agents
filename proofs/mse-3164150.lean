import OMAStatements.S_mse_3164150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3164150.main := by
  refine ⟨{ toFun := fun n => n.1 / 2, invFun := fun m => ⟨2 * m, dvd_mul_right 2 m⟩, left_inv := ?_, right_inv := ?_ }⟩
  · rintro ⟨n, k, rfl⟩
    simp
  · intro m
    simp
