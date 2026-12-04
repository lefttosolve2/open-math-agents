import OMAStatements.S_mse_2623643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2623643.main := by
  intro x hx
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  have e : (k + 1) ^ 2 + 2 * (k + 1) - 3 = k * (k + 4) := by
    have : (k + 1) ^ 2 + 2 * (k + 1) = k * (k + 4) + 3 := by ring
    omega
  rw [e, Nat.prime_mul_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
  · intro h
    have hk : k = 1 := by omega
    subst hk
    right
    norm_num
