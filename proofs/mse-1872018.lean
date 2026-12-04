import OMAStatements.S_mse_1872018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1872018.main := by
  rintro p q r ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨m, hm⟩
  push_cast at hm
  rcases Int.even_or_odd' m with ⟨d, rfl | rfl⟩
  · have e1 : (2 * (a : ℤ) + 1) ^ 2 - 4 * (2 * (b : ℤ) + 1) * (2 * (c : ℤ) + 1)
        = 2 * (2 * (a : ℤ) ^ 2 + 2 * a - 2 * (2 * (b : ℤ) + 1) * (2 * (c : ℤ) + 1)) + 1 := by ring
    have e2 : 2 * d * (2 * d) = 2 * (2 * d * d) := by ring
    rw [e1, e2] at hm
    omega
  · obtain ⟨s, hs⟩ := Int.even_mul_succ_self (a : ℤ)
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self d
    have e : (2 * (a : ℤ) + 1) ^ 2 - 4 * (2 * (b : ℤ) + 1) * (2 * (c : ℤ) + 1) - (2 * d + 1) * (2 * d + 1)
        = 4 * ((a : ℤ) * (a + 1)) - 4 * (d * (d + 1)) - 8 * (2 * (b : ℤ) * c + b + c) - 4 := by ring
    rw [hm, sub_self, hs, ht] at e
    omega
