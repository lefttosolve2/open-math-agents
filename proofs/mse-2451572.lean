import OMAStatements.S_mse_2451572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2451572.main := by
  intro α a b hb h
  have hbb : b = α * (-a - α) - 1 := by linear_combination h
  refine ⟨α ^ 2 + 1, (-a - α) ^ 2 + 1, ?_, ?_, ?_⟩
  · have h0 : α ≠ 0 := by
      rintro rfl
      apply hb
      rw [hbb]
      ring
    have := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 h0))
    linarith
  · have h0 : -a - α ≠ 0 := by
      intro h0
      apply hb
      rw [hbb, h0]
      ring
    have := lt_of_le_of_ne (sq_nonneg (-a - α)) (Ne.symm (pow_ne_zero 2 h0))
    linarith
  · rw [hbb]
    ring
