import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R3

open Finset

/-- The pairwise shift gcds have uniformly boundedly many maximal
elements under divisibility. Equivalently, a bounded set of actual pairs
supplies gcds divisible by every pairwise gcd. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := n.primeFactors
    let f := fun q => q ^ n.factorization q + 1
    ∃ T : Finset (ℕ × ℕ), T.card ≤ K ∧
      (∀ t ∈ T, t.1 ∈ s ∧ t.2 ∈ s ∧ t.1 ≠ t.2) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ t ∈ T,
        Nat.gcd (f a) (f b) ∣ Nat.gcd (f t.1) (f t.2)

/-- A single pair of distinct shifted components has uniformly boundedly
many distinct common prime factors. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, a ≠ b →
      (Nat.gcd (a ^ n.factorization a + 1) (b ^ n.factorization b + 1)).primeFactors.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H1 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K * L, fun n hn => ?_⟩
  obtain ⟨T, hT, hvalid, hcover⟩ := hK n hn
  let f := fun q => q ^ n.factorization q + 1
  let G := fun t : ℕ × ℕ => Nat.gcd (f t.1) (f t.2)
  let F := fun t => (G t).primeFactors
  apply le_trans (b := (T.biUnion F).card)
  · apply card_le_card
    intro p hp
    obtain ⟨hprime, _, hc⟩ := mem_filter.mp hp
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
    obtain ⟨ha, hpa⟩ := mem_filter.mp ha
    obtain ⟨hb, hpb⟩ := mem_filter.mp hb
    obtain ⟨t, ht, hd⟩ := hcover a ha b hb hab
    apply mem_biUnion.mpr
    refine ⟨t, ht, Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hprime,
      dvd_trans (Nat.dvd_gcd hpa hpb) hd, ?_⟩⟩
    simp [G, f, Nat.gcd_eq_zero_iff]
  · calc
      (T.biUnion F).card ≤ ∑ t ∈ T, (F t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ T, L := sum_le_sum fun t ht => by
        obtain ⟨ha, hb, hab⟩ := hvalid t ht
        exact hL n hn t.1 ha t.2 hb hab
      _ = T.card * L := by simp
      _ ≤ K * L := Nat.mul_le_mul_right L hT

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R3
