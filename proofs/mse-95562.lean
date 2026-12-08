import OMAStatements.S_mse_95562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_95562.main := by
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have h4 : z ^ 4 = z := by linear_combination z * h3
  have hinv : 1 / z = z ^ 2 := by
    rw [div_eq_iff hz0]
    linear_combination -h3
  rw [h4, hinv]
  linear_combination hz
