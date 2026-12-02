import OMAStatements.S_mse_1280758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1280758.main := by
  intro x y hx hy
  constructor
  · rintro ⟨k, hk⟩
    have hk4 : k < 4 := by
      by_contra hc
      push_neg at hc
      nlinarith [Nat.mul_le_mul_left (2 * x + 7 * y) hc]
    interval_cases k <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by ring⟩
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
