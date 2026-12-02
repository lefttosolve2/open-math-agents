import OMAStatements.S_mse_1856597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1856597.main := by
  intro a h
  by_cases h0 : a = 0
  · right; left; exact h0
  · have h1 : a * a ∣ a * 1 := by
      rw [mul_one, ← pow_two]
      exact h
    have h2 : a ∣ 1 := (mul_dvd_mul_iff_left h0).mp h1
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h2) with h3 | h3
    · right; right; exact h3
    · left; exact h3
