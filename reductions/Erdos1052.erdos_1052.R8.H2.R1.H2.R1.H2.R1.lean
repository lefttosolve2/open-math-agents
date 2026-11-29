import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1_H2_R1

-- Each selected successor contributes a factor of three to the unitary divisor sum.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.erase 2).filter (fun p => 3 ∣ p ^ n.factorization p + 1)).card
      ≤ n.factorization 3

-- Control the exponent available at three.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    n.factorization 3 ≤ B

-- When there are many odd factors, a positive proportion of their successors
-- must be multiples of three, up to a bounded exceptional count.
def H3 : Prop :=
  ∃ C D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ((n.primeFactors.erase 2).filter (fun p => ¬ 3 ∣ p ^ n.factorization p + 1)).card ≤
      C * ((n.primeFactors.erase 2).filter (fun p => 3 ∣ p ^ n.factorization p + 1)).card + D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1.H2 := by
  rintro hcount ⟨B, hB⟩ ⟨C, D, hCD⟩
  refine ⟨B + (C * B + D), ?_⟩
  intro n hn ha
  have h := (hcount n hn).trans (hB n hn ha)
  have hother := (hCD n hn ha).trans (Nat.add_le_add_right (Nat.mul_le_mul_left C h) D)
  simpa only [Finset.card_filter_add_card_filter_not] using Nat.add_le_add h hother

end OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1_H2_R1
