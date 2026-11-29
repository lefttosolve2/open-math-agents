import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := by
  intro p e hp he
  obtain ⟨k, rfl⟩ := he
  have hp2 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp] <;> norm_num
  have h2 : p ^ (2 * k) % 3 = 1 := by rw [pow_mul, Nat.pow_mod, hp2, one_pow] <;> norm_num
  have h3 : p ^ (2 * k + 1) % 3 = 2 := by rw [pow_succ, Nat.mul_mod, h2, hp] <;> norm_num
  omega

