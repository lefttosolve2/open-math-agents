import OMAStatements.S_mse_533795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_533795.main := by
  refine ⟨fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y => by rw [abs_sub_comm], fun x y z => ?_⟩
  · rcases min_cases (1 : ℝ) |x - y| with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h
      norm_num at h
    · rw [e, abs_eq_zero, sub_eq_zero] at h
      exact h
  · rw [h, sub_self, abs_zero]
    exact min_eq_right zero_le_one
  · have t := abs_sub_le x y z
    have m1 : min 1 |x - z| ≤ 1 := min_le_left _ _
    have m2 : min 1 |x - z| ≤ |x - z| := min_le_right _ _
    rcases min_cases (1 : ℝ) |x - y| with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases min_cases (1 : ℝ) |y - z| with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rw [e1, e2] <;> linarith [abs_nonneg (x - y), abs_nonneg (y - z)]
