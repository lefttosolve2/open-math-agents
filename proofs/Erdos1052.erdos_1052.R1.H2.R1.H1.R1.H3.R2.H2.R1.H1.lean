import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

/-! Exact 2-adic valuation of 1 + p modulo 4 for odd primes p. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp hp3
  have hodd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    exact Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
  have h2dvd : 2 ∣ 1 + p := by omega
  have hge1 : 1 ≤ (1 + p).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd
  refine ⟨hge1, ?_, ?_⟩
  · intro h3
    have h4 : 2 ^ 2 ∣ 1 + p := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
  · intro h1
    have hnot4 : ¬ 2 ^ 2 ∣ 1 + p := by omega
    have hlt2 : (1 + p).factorization 2 < 2 := by
      by_contra hge2
      push Not at hge2
      exact hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
    omega
