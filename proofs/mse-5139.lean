import OMAStatements.S_mse_5139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5139.main := by
  intro n
  have h1 : ⌊(8 * (n : ℝ) + 13) / 25⌋ = (8 * n + 13) / 25 := by
    have h := Int.floor_div_natCast (((8 * n + 13 : ℤ)) : ℝ) 25
    rw [Int.floor_intCast] at h
    push_cast at h
    exact h
  have h2 : ⌊((n : ℝ) - 17) / 25⌋ = (n - 17) / 25 := by
    have h := Int.floor_div_natCast (((n - 17 : ℤ)) : ℝ) 25
    rw [Int.floor_intCast] at h
    push_cast at h
    exact h
  rw [h2]
  have h3 : ⌊((n : ℝ) - 12 - (((n - 17) / 25 : ℤ) : ℝ)) / 3⌋ = (n - 12 - (n - 17) / 25) / 3 := by
    have h := Int.floor_div_natCast (((n - 12 - (n - 17) / 25 : ℤ)) : ℝ) 3
    rw [Int.floor_intCast] at h
    push_cast at h
    exact h
  rw [h1, h3]
  omega
