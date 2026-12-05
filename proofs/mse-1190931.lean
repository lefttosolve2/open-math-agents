import OMAStatements.S_mse_1190931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1190931.main := by
  rintro m ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hc : (a * b) ^ 3 = (m + 2) ^ 3 + 1 := by
    rw [mul_pow, ← ha, ← hb]
    ring
  rcases Nat.lt_or_ge (a * b) (m + 3) with h | h
  · have h' : a * b ≤ m + 2 := by omega
    have := Nat.pow_le_pow_left h' 3
    omega
  · have := Nat.pow_le_pow_left h 3
    have e : (m + 3) ^ 3 = (m + 2) ^ 3 + 3 * m ^ 2 + 15 * m + 19 := by ring
    omega
