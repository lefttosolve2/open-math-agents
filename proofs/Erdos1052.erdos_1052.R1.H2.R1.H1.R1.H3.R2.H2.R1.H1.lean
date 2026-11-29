import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @C3lly91

namespace OMA.GrokTwoAdicSucc

theorem two_adic_succ_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    1 ≤ (1 + p).factorization 2 ∧
      (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
      (p % 4 = 1 → (1 + p).factorization 2 = 1) := by
  have hne2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hne2
  have hpos : 1 + p ≠ 0 := by omega
  have h2 : 2 ∣ 1 + p := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k + 1, ?_⟩
    omega
  have hv1 : 1 ≤ (1 + p).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mp (by simpa using h2)
  refine ⟨hv1, ?_, ?_⟩
  · intro hmod
    have h4 : 4 ∣ 1 + p := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mp (by norm_num; exact h4)
  · intro hmod
    have hn4 : ¬ 4 ∣ 1 + p := by omega
    have hvle : (1 + p).factorization 2 ≤ 1 := by
      by_contra h
      have : 2 ≤ (1 + p).factorization 2 := by omega
      have : 4 ∣ 1 + p :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mpr (by norm_num; exact this)
      exact hn4 this
    omega

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  exact two_adic_succ_prime hp h3

end OMA.GrokTwoAdicSucc

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 :=
  OMA.GrokTwoAdicSucc.solution
