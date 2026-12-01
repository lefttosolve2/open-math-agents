import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3
import Mathlib.NumberTheory.Bertrand

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3.H1 := by
  intro k N hk hN
  obtain ⟨p, hp, h1, h2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (k * N) (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨p, hp, h1, ?_⟩
  rw [mul_assoc]
  exact h2
