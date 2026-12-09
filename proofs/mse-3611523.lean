import OMAStatements.S_mse_3611523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3611523.main := by
  intro a b c d hd hs x hx
  obtain ⟨m, hm⟩ := hd
  obtain ⟨s, hs⟩ := hs
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' x
  · have h : (2 : ℤ) * (4 * a * k ^ 3 + 2 * b * k ^ 2 + c * k + m) + 1 = 0 := by
      linear_combination hx - hm
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t + 1 = 0 := ⟨_, h⟩
    omega
  · have h : (2 : ℤ) * (4 * a * k ^ 3 + 6 * a * k ^ 2 + 3 * a * k + 2 * b * k ^ 2 + 2 * b * k + c * k + s) + 1 = 0 := by
      linear_combination hx - hs
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t + 1 = 0 := ⟨_, h⟩
    omega
