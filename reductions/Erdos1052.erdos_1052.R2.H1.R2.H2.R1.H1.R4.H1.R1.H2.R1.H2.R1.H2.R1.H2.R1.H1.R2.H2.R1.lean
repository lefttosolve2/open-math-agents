import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Each odd prime power contributes an even factor to the unitary divisor sum.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

-- Simultaneous large valuations at 2 and a split odd prime are uniformly bounded.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 →
      min (n.factorization 2) (n.factorization p) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  rintro count ⟨C, bound⟩
  refine ⟨C + 2, ?_⟩
  intro n hn hc p hp ho hm he a e hd hnd T hT _
  have hmin := bound n hn hc p hp ho hm
  have small : n.factorization 2 ≤ C := by
    rcases min_le_iff.mp hmin with h | h
    · exact h
    · omega
  exact (Finset.card_le_card hT).trans ((count n hn).trans (by omega))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
