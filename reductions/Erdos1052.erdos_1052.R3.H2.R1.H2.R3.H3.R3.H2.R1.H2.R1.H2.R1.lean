import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1

/-- Uniform bound on the odd prime support of a component successor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      ((p ^ n.factorization p + 1).primeFactors.erase 2).card ≤ A

/-- Each contributing component consumes at least one unit of the odd prime valuation
in the product of the component successors, which equals twice the number. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors.erase 2,
    ((n.primeFactors.erase 2).filter fun q =>
      p ∣ q ^ n.factorization q + 1).card ≤ n.factorization p

/-- Uniform bound on the exponents of the odd prime components. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, n.factorization p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ hv ⟨B, hb⟩
  refine ⟨A + B + 1, ?_⟩
  intro n hn hk p hp
  let U := (p ^ n.factorization p + 1).primeFactors.erase 2
  let V := (n.primeFactors.erase 2).filter fun q => p ∣ q ^ n.factorization q + 1
  apply (Finset.card_le_card (t := insert p (U ∪ V)) ?_).trans
  · have hu : U.card ≤ A := ha n hn hk p hp
    have hv' : V.card ≤ B := (hv n hn p hp).trans (hb n hn hk p hp)
    have hi := Finset.card_insert_le p (U ∪ V)
    have hj := Finset.card_union_le U V
    omega
  · intro q hq
    obtain ⟨hs, he | hd | hd⟩ := Finset.mem_filter.mp hq
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hs
      have hprime := (Nat.mem_primeFactors.mp hm).1
      exact Finset.mem_insert_of_mem (Finset.mem_union_left V (Finset.mem_erase.mpr
        ⟨hne, Nat.mem_primeFactors.mpr ⟨hprime, hd, by positivity⟩⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right U (Finset.mem_filter.mpr ⟨hs, hd⟩))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1
