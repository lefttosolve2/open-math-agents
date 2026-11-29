import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1_H1_R1

-- Every prime of m divides some block successor by the product identity.
-- Ask how many successors are needed to witness all these divisibilities.
def H1 : Prop :=
  ∃ C : ℕ, ∀ m p : ℕ, p.Prime → p ≠ 2 → p.Coprime m →
    p ≤ 4 * padicValNat 2 m →
    (p + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
      2 * m * p →
    ∃ S : Finset ℕ, S ⊆ insert (p + 1)
      (m.primeFactors.image fun q => 1 + q ^ m.factorization q) ∧
      S.card ≤ C ∧ ∀ r ∈ m.primeFactors, ∃ s ∈ S, r ∈ s.primeFactors

-- Independently control the number of distinct primes dividing any
-- single successor. This also covers the successor of the removed prime.
def H2 : Prop :=
  ∃ D : ℕ, ∀ m p : ℕ, p.Prime → p ≠ 2 → p.Coprime m →
    p ≤ 4 * padicValNat 2 m →
    (p + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
      2 * m * p →
    ∀ s ∈ insert (p + 1)
      (m.primeFactors.image fun q => 1 + q ^ m.factorization q),
      s.primeFactors.card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1.H1 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨C * D, ?_⟩
  intro m p hp hodd hcop hsmall heq
  obtain ⟨S, hS, hcard, hcover⟩ := hC m p hp hodd hcop hsmall heq
  have hsub : m.primeFactors ⊆ S.biUnion Nat.primeFactors := by
    intro r hr
    exact Finset.mem_biUnion.mpr (hcover r hr)
  calc
    m.primeFactors.card ≤ (S.biUnion Nat.primeFactors).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ S, s.primeFactors.card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S, D := Finset.sum_le_sum fun s hs =>
      hD m p hp hodd hcop hsmall heq s (hS hs)
    _ = S.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D hcard

end OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1_H1_R1
