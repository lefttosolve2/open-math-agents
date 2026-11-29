import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hne : 1 + p ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.prime_two.dvd_iff_one_le_factorization hne).mp ⟨(1 + p) / 2, by omega⟩
  · intro h4
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp ⟨(1 + p) / 4, by omega⟩
  · intro h1
    have hge1 : 1 ≤ (1 + p).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization hne).mp ⟨(1 + p) / 2, by omega⟩
    have hlt2 : ¬ 2 ≤ (1 + p).factorization 2 := by
      intro h2
      have hd4 : 2 ^ 2 ∣ 1 + p := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h2
      obtain ⟨k, hk⟩ := hd4
      omega
    omega
