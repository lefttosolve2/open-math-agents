import OMAStatements.S_mse_4191152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4191152.main := by
  rintro ⟨x, y, h⟩
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' x <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' y
  · have e : 4 * (a ^ 2 - b ^ 2) = 10 := by linear_combination h
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 4 * t = 10 := ⟨_, e⟩
    omega
  · have e : 4 * (a ^ 2 - b ^ 2 - b) - 1 = 10 := by linear_combination h
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 4 * t - 1 = 10 := ⟨_, e⟩
    omega
  · have e : 4 * (a ^ 2 + a - b ^ 2) + 1 = 10 := by linear_combination h
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 4 * t + 1 = 10 := ⟨_, e⟩
    omega
  · have e : 4 * (a ^ 2 + a - b ^ 2 - b) = 10 := by linear_combination h
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 4 * t = 10 := ⟨_, e⟩
    omega
