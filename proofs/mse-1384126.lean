import OMAStatements.S_mse_1384126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1384126.main := by
  rintro a b ha hb ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  rcases le_total b a with hab | hab
  · have h1 : a < y := by
      by_contra h
      push_neg at h
      have := Nat.pow_le_pow_left h 2
      omega
    have h2 : y < a + 1 := by
      by_contra h
      push_neg at h
      have := Nat.pow_le_pow_left h 2
      nlinarith
    omega
  · have h1 : b < x := by
      by_contra h
      push_neg at h
      have := Nat.pow_le_pow_left h 2
      omega
    have h2 : x < b + 1 := by
      by_contra h
      push_neg at h
      have := Nat.pow_le_pow_left h 2
      nlinarith
    omega
