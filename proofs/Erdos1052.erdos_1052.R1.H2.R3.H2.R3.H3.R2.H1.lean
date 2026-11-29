import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R2.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro p e
  have h1 : ∀ k, p % 3 = 1 → p ^ k % 3 = 1 := fun k h => by
    rw [Nat.pow_mod, h, one_pow]
  have h2 : ∀ k, p % 3 = 2 → p ^ (2 * k) % 3 = 1 := fun k h => by
    have hp2 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]
    rw [pow_mul, Nat.pow_mod, hp2, one_pow]
  have h3 : ∀ k, p % 3 = 2 → p ^ (2 * k + 1) % 3 = 2 := fun k h => by
    rw [pow_succ, Nat.mul_mod, h2 k h, h]
  constructor
  · rintro ⟨hp, k, rfl⟩
    have := h3 k hp
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · have := h1 e hp
      omega
    · have := h2 k hp
      rw [two_mul] at this
      omega

