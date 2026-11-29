import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1_H1_R1

/-- The order at a seed prime divides twice the exponent but does not divide the exponent. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ∀ p ∈ (2 ^ a + 1).primeFactors,
    orderOf (2 : ZMod p) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod p) ∣ a

/-- Bound the number of divisors acquired by doubling the positive two-adic exponent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    let a := n.factorization 2
    0 < a → ((2 * a).divisors \ a.divisors).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1.H1 := by
  classical
  rintro horder ⟨K, hbound⟩
  refine ⟨K + 1, ?_⟩
  intro n hn he hs
  let a := n.factorization 2
  change ((2 ^ a + 1).primeFactors.image _).card ≤ K + 1
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    apply le_trans (Finset.card_le_card (t := (2 * a).divisors \ a.divisors) ?_)
    · exact (hbound n hn he hs hpos).trans (Nat.le_succ K)
    · intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hdvd, hndvd⟩ := horder a hpos p hp
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by positivity⟩,
        fun h => hndvd (Nat.mem_divisors.mp h).1⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1_H1_R1
