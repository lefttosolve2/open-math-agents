import OMAStatements.S_mo_199245
import Mathlib

-- Eliminating x gives y^3 - 3y - 2 = (y - 2)(y + 1)^2 = 0, so y = 2 or y = -1,
-- and x = y^2 - 2 follows.

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (y - 2) * (y + 1) ^ 2 = 0 := by
      rw [← h1] at h2
      linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · left
      have hy : y = 2 := by linear_combination h
      refine ⟨?_, hy⟩
      rw [← h1, hy]; norm_num
    · right
      have hy : y = -1 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.mp h
        linear_combination this
      refine ⟨?_, hy⟩
      rw [← h1, hy]; norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> norm_num
