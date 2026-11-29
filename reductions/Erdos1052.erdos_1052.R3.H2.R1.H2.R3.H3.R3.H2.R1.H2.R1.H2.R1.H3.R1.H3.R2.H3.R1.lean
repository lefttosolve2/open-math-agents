import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1

/-- The successive odd prime-power layers of the exponent force distinct
prime divisors congruent to one modulo p. One layer is allowed to be
exceptional, as happens for base two and exponent three. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → q.Prime → 0 < e → p ∣ q ^ e + 1 →
    e.factorization p ≤
      ((q ^ e + 1).primeFactors.filter (fun r => p ∣ r - 1)).card + 1

/-- Uniformly bound the number of primes in this residue class occurring
in a single contributing unitary divisor-sum factor. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
      p ∣ q ^ n.factorization q + 1 →
      ((q ^ n.factorization q + 1).primeFactors.filter (fun r => p ∣ r - 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H3 := by
  rintro layers ⟨C, count⟩
  refine ⟨C + 1, ?_⟩
  intro n hn hk p hp q hq hd
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have he := hqprime.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hq).2.1
  exact (layers p q _ (Nat.prime_of_mem_primeFactors hmem) hne hqprime he hd).trans
    (Nat.add_le_add_right (count n hn hk p hp q hq hd) 1)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1
