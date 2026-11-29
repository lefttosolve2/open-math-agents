import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R2_H3_R1

/-- Taking an odd prime valuation in the unitary divisor sum product. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors.erase 2,
    n.factorization p = ∑ q ∈ n.primeFactors.filter
      (fun q => p ∣ q ^ n.factorization q + 1), (q ^ n.factorization q + 1).factorization p

/-- A uniform bound on how many distinct component successors share an odd prime. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      (n.primeFactors.filter fun q => p ∣ q ^ n.factorization q + 1).card ≤ D

/-- A uniform bound on the multiplicity contributed by a single successor. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
      (q ^ n.factorization q + 1).factorization p ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R2.H3 := by
  classical
  rintro hs ⟨D, hd⟩ ⟨M, hm⟩
  refine ⟨D * M, ?_⟩
  intro n hn hk p hp
  rw [hs n hn p hp]
  let S := n.primeFactors.filter fun q => p ∣ q ^ n.factorization q + 1
  calc
    _ ≤ ∑ q ∈ S, M := Finset.sum_le_sum fun q hq =>
      hm n hn hk p hp q (Finset.mem_filter.mp hq).1
    _ = S.card * M := by simp
    _ ≤ D * M := Nat.mul_le_mul_right M (hd n hn hk p hp)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R2_H3_R1
