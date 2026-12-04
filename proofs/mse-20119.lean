import OMAStatements.S_mse_20119
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_20119.main := by
  intro s g hg
  constructor
  · rintro ⟨x, y, rfl, h⟩
    rw [← h]
    exact dvd_add (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)
  · rintro ⟨k, rfl⟩
    refine ⟨g, g * k - g, by ring, ?_⟩
    rw [Int.gcd_sub_self_right, Int.gcd_mul_right_right, Int.natAbs_of_nonneg hg.le]
