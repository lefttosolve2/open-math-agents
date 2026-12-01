import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2_H2_R1

/-- The odd valuation of the unitary divisor sum comes from the factors it divides. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization q =
      ∑ p ∈ n.primeFactors.filter (fun p => q ∣ 1 + p ^ n.factorization p),
        (1 + p ^ n.factorization p).factorization q

/-- Bound the number of prime powers contributing to a fixed odd prime. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => q ∣ 1 + p ^ n.factorization p)).card ≤ C

/-- Bound the contribution of a single Euler factor to a fixed odd prime. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2.H2 := by
  intro hsum hcount hterm q hq ho
  obtain ⟨C, hC⟩ := hcount q hq ho
  obtain ⟨D, hD⟩ := hterm q hq ho
  refine ⟨C * D, ?_⟩
  intro n hn
  rw [hsum q hq ho n hn]
  let S := n.primeFactors.filter (fun p => q ∣ 1 + p ^ n.factorization p)
  calc
    _ ≤ ∑ p ∈ S, D := Finset.sum_le_sum fun p hp =>
      hD n hn p (Finset.mem_filter.mp hp).1
    _ = S.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R2_H2_R1
