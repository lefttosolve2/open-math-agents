import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- Bound the primes in the residue class of minus one which divide n exactly once. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2,
      (n.primeFactors.filter fun q => n.factorization q = 1 ∧ p ∣ q + 1).card ≤ A

/-- Uniformly bound the number of distinct prime squares dividing n. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    (n.primeFactors.filter fun q => 2 ≤ n.factorization q).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn hk p hp
  let S := n.primeFactors.filter fun q => n.factorization q = 1 ∧ p ∣ q + 1
  let T := n.primeFactors.filter fun q => 2 ≤ n.factorization q
  apply le_trans (b := (S ∪ T).card)
  · apply Finset.card_le_card
    intro q hq
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_union.mpr
    by_cases he : n.factorization q = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hq, he, by simpa [he] using hd⟩)
    · have hpos : n.factorization q ≠ 0 := by
        simpa [← Nat.support_factorization] using hq
      exact Or.inr (Finset.mem_filter.mpr ⟨hq, by omega⟩)
  · exact (Finset.card_union_le S T).trans (Nat.add_le_add (hA n hn hk p hp) (hB n hn hk))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
