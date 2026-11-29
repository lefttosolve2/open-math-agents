import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- A Fermat congruence lifting modulo the prime square forces the
contributing plus factor to lift modulo the same square. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → q.Prime → p ∣ q ^ e + 1 →
    p ^ 2 ∣ q ^ (p - 1) - 1 → p ^ 2 ∣ q ^ e + 1

/-- Finitely many prime pairs occur with square divisibility in a
contributing plus factor whose exponent is coprime to the receiver.
Here the exponent has had its full receiver-prime part removed. -/
def H2 : Prop :=
  ∃ s : Finset (ℕ × ℕ), ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    10 ≤ n.primeFactors.card → ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
    p ^ 2 ∣ q ^ (n.factorization q / p ^ (n.factorization q).factorization p) + 1 →
    (p, q) ∈ s

/-- Removing the receiver-prime part of an exponent preserves a plus
congruence modulo an odd prime. -/
def H3 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p ∣ q ^ e + 1 →
    p ∣ q ^ (e / p ^ e.factorization p) + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro lift ⟨s, hs⟩ strip
  let f : ℕ × ℕ → ℕ := fun a => a.2 ^ (a.1 - 1)
  let k := s.sup f + 1
  refine ⟨k, ?_⟩
  intro n hn hc p hp q hq hd hhigh
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors hm
  have qp := Nat.prime_of_mem_primeFactors hq
  have hsq := dvd_trans (pow_dvd_pow p (show 2 ≤ k + 1 by dsimp [k]; omega)) hhigh
  have hmem := hs n hn hc p hp q hq (lift p q _ pp hne qp (strip p q _ pp hne hd) hsq)
  have hb : f (p, q) ≤ s.sup f := Finset.le_sup hmem
  change q ^ (p - 1) ≤ s.sup f at hb
  have hp1 := pp.one_lt
  have hq1 := qp.one_lt
  have hpos : 1 < q ^ (p - 1) := one_lt_pow₀ hq1 (by omega)
  have hu := Nat.le_of_dvd (show 0 < q ^ (p - 1) - 1 by omega) hhigh
  have hl := Nat.lt_pow_self hp1 (n := k + 1)
  dsimp [k] at hl hu
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
