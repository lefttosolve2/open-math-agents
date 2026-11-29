import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2_H1_R1

/-- Bound the number of prime factors in the exceptional cases missed by base three. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 7 → Odd (n.factorization p) →
      ¬ (3 ∈ n.primeFactors ∧ p ∣ 1 + 3 ^ n.factorization 3) →
        n.primeFactors.card ≤ K

/-- Unitary perfect numbers with boundedly many distinct primes are bounded. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n ≤ M

/-- A prime congruent to seven modulo eight must divide an odd-base Euler factor. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors, p % 8 = 7 →
    ∃ q ∈ n.primeFactors, Odd q ∧ p ∣ 1 + q ^ n.factorization q

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨K, hK⟩ hbounded hsource
  obtain ⟨M, hM⟩ := hbounded K
  refine ⟨max 3 M, ?_⟩
  intro n hn p hp hseven hodd
  by_cases h : 3 ∈ n.primeFactors ∧ p ∣ 1 + 3 ^ n.factorization 3
  · exact ⟨3, h.1, by decide, le_max_left _ _, h.2⟩
  · obtain ⟨q, hq, ho, hd⟩ := hsource n hn p hp hseven
    have hnM := hM n hn (hK n hn p hp hseven hodd h)
    have hqn := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
      (Nat.dvd_of_mem_primeFactors hq)
    exact ⟨q, hq, ho, hqn.trans (hnM.trans (le_max_right _ _)), hd⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2_H1_R1
