import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Each odd prime power contributes an even factor to the unitary divisor sum.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

-- Simultaneous large valuations at 2 and at a prime congruent to 1 modulo 8.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 1 →
      min (n.factorization 2) (n.factorization p) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  rintro hcount ⟨C, hmin⟩
  refine ⟨C + 2, ?_⟩
  intro n hn hc p hp _ hm he a e _ _ r _ d
  have h := hmin n hn hc p hp hm
  have htotal := hcount n hn
  have htwo : n.factorization 2 ≤ C := by omega
  exact (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans
    ((Finset.card_filter_le _ _).trans (by omega : n.primeFactors.card ≤ C + 2)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
