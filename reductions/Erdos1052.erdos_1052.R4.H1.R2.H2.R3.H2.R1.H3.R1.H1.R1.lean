import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1_H1_R1

/-- A bounded set of sources suffices to witness all occupied collision scales. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors
    let L := fun q : ℕ => Nat.gcd (1 + q) (1 + q ^ n.factorization q)
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card ≤ K ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, q ≠ r → p ∣ L q → p ∣ L r →
        ∃ t ∈ T, ∃ s ∈ S, ∃ u ∈ S, u ≠ t ∧ s ∣ L t ∧ s ∣ L u ∧ s.log2 = p.log2

/-- A single source participates in collisions in boundedly many scales. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors
    let L := fun q : ℕ => Nat.gcd (1 + q) (1 + q ^ n.factorization q)
    ∀ t ∈ S, ((S.filter (fun s => s ∣ L t ∧ ∃ u ∈ S, u ≠ t ∧ s ∣ L u)).image Nat.log2).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨K * D, fun n hn => ?_⟩
  obtain ⟨T, hT, hsize, hcover⟩ := hK n hn
  let S := n.primeFactors
  let L := fun q : ℕ => Nat.gcd (1 + q) (1 + q ^ n.factorization q)
  let C := fun t : ℕ =>
    (S.filter (fun s => s ∣ L t ∧ ∃ u ∈ S, u ≠ t ∧ s ∣ L u)).image Nat.log2
  apply le_trans (b := (T.biUnion C).card)
  · apply Finset.card_le_card
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hp, q, hq, r, hr, hne, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨t, ht, s, hs, u, hu, hne, hst, hsu, he⟩ := hcover p hp q hq r hr hne h1 h2
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr
      ⟨s, Finset.mem_filter.mpr ⟨hs, hst, u, hu, hne, hsu⟩, he⟩⟩
  · calc
      _ ≤ ∑ t ∈ T, (C t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, D := Finset.sum_le_sum fun t ht => hD n hn t (hT ht)
      _ = T.card * D := by simp
      _ ≤ K * D := Nat.mul_le_mul_right D hsize

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H3_R1_H1_R1
