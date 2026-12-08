import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H3 := by
  intro a ha
  obtain ⟨k, hk⟩ : (2 : ℕ) ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hnd : ¬ (2 : ℕ) ∣ 1 + 2 ^ a := by
    rw [hk]
    omega
  refine ⟨Nat.factorization_eq_zero_of_not_dvd hnd, ?_⟩
  rw [hk]
  exact ⟨k, by ring⟩
