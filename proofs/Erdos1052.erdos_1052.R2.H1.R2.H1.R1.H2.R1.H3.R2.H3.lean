import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2

-- Shorter proof: ported from the twin step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H3.R2.H3 (identical hypothesis statement).
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2.H3 := by
  intro a ha
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hn : ¬ 2 ∣ 1 + 2 ^ a := by omega
  refine ⟨Nat.factorization_eq_zero_of_not_dvd hn, ?_⟩
  obtain ⟨c, hc⟩ := h2
  exact ⟨c, by omega⟩
