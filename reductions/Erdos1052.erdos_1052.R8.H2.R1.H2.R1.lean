import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1

-- Take the valuation at two of the product formula for the unitary divisor sum.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (p ^ n.factorization p + 1)

-- Bound the number of odd prime-power factors.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (n.primeFactors.erase 2).card ≤ K

-- Bound the power of two dividing one plus any odd prime-power factor.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ p ∈ n.primeFactors.erase 2, padicValNat 2 (p ^ n.factorization p + 1) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R8_H2_R1.H2 := by
  rintro hsum ⟨K, hK⟩ ⟨B, hB⟩
  refine ⟨K * B, ?_⟩
  intro n hn ha
  calc
    padicValNat 2 n ≤ padicValNat 2 n + 1 := by omega
    _ = _ := hsum n hn ha
    _ ≤ ∑ _p ∈ n.primeFactors.erase 2, B := Finset.sum_le_sum (hB n hn ha)
    _ = (n.primeFactors.erase 2).card * B := by simp
    _ ≤ K * B := Nat.mul_le_mul_right B (hK n hn ha)

end OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1
