import OMAStatements.S_mse_876435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_876435.main := by
  intro p hp hq
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have e : (q + 2) ^ 4 + 4 = ((q + 2) ^ 2 + 2 * (q + 2) + 2) * ((q + 1) ^ 2 + 1) := by ring
  rw [e] at hq
  rcases Nat.prime_mul_iff.mp hq with ⟨_, h⟩ | ⟨_, h⟩ <;> nlinarith
