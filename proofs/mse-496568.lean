import OMAStatements.S_mse_496568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_496568.main := by
  rintro ⟨a, d, hd, h⟩
  have ha := h 0
  simp only [zero_mul, add_zero] at ha
  have h2 := h a
  rw [show a + a * d = a * (1 + d) by ring] at h2
  rcases Nat.prime_mul_iff.mp h2 with ⟨_, h3⟩ | ⟨_, h3⟩
  · omega
  · subst h3
    exact Nat.not_prime_one ha
