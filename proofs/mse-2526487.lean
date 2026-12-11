import OMAStatements.S_mse_2526487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2526487.main := by
  rintro ⟨a, h1, h2⟩
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  rw [h1, h2] at h
  norm_num at h
