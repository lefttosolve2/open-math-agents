import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-- Removing the full odd prime power from the exponent separates the two valuations. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → q.Prime → 0 < e → p ∣ q ^ e + 1 →
    (q ^ e + 1).factorization p =
      (q ^ (e / p ^ e.factorization p) + 1).factorization p + e.factorization p

/-- Bound the valuation at the exponent with its p-part removed. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
      let e := n.factorization q
      p ∣ q ^ e + 1 → (q ^ (e / p ^ e.factorization p) + 1).factorization p ≤ A

/-- Bound the depth of a contributing odd prime in the component exponent. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
      p ∣ q ^ n.factorization q + 1 → (n.factorization q).factorization p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  rintro lift ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, ?_⟩
  intro n hn hk p hp q hq
  by_cases hd : p ∣ q ^ n.factorization q + 1
  · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have he := hqprime.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hq).2.1
    rw [lift p q _ (Nat.prime_of_mem_primeFactors hmem) hne hqprime he hd]
    exact Nat.add_le_add (ha n hn hk p hp q hq hd) (hb n hn hk p hp q hq hd)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
