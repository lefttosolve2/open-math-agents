import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R1

/-- For a seed giving two admissible simple primes, some term of its
doubling sequence has an odd prime divisor of uniformly bounded size. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ b : ℕ, (∀ i < 2, 1 + 2 ^ i * b ∈ S ∧ (1 + 2 ^ i * b) % 3 ≠ 2) →
      ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≤ D ∧ ∃ j : ℕ, q ∣ 1 + 2 ^ j * b

/-- An odd prime divisor recurs within its first two periods. At the
second occurrence the term exceeds the divisor and hence is composite. -/
def H2 : Prop :=
  ∀ b q : ℕ, 0 < b → q.Prime → q ≠ 2 →
    (∃ j : ℕ, q ∣ 1 + 2 ^ j * b) →
    ∃ i < 2 * q, ¬ (1 + 2 ^ i * b).Prime

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1.H1 := by
  rintro ⟨D, localFactor⟩ obstruct
  refine ⟨2 * D + 1, ?_⟩
  intro n S hn hp hs hm b k run
  by_contra! hk
  have pair := localFactor n hn hp hs hm b (fun i hi => run i (by omega))
  obtain ⟨q, hq, hodd, hD, hj⟩ := pair
  have primeTerm : ∀ i < k, (1 + 2 ^ i * b).Prime := fun i hi =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (run i hi).1).1
  have hb : 0 < b := by
    by_contra! hz
    have h := primeTerm 0 (by omega)
    simp [show b = 0 by omega] at h
  obtain ⟨i, hi, composite⟩ := obstruct b q hb hq hodd hj
  exact composite (primeTerm i (by omega))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R1
