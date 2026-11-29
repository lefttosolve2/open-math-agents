import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Uniformly bound the number of repeated prime factors in the sieved family.
def H1 : Prop :=
  ∃ B : ℕ, ∀ a t : ℕ, Odd t →
    (∑ d ∈ Erdos1052.properUnitaryDivisors ((2 ^ a + 1) * t), d) + t =
      2 ^ a * t →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ (2 ^ a + 1) * t → 128 ≤ q) →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ (2 ^ a + 1) * t ∧
      p ≤ 526 * (a + 1) * (a + 4)) →
    (((2 ^ a + 1) * t).primeFactors.filter fun q => q ^ 2 ∣ ((2 ^ a + 1) * t)).card ≤ B

-- With bounded repeated prime support, bound the primes occurring just once.
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ a t : ℕ, Odd t →
    (∑ d ∈ Erdos1052.properUnitaryDivisors ((2 ^ a + 1) * t), d) + t =
      2 ^ a * t →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ (2 ^ a + 1) * t → 128 ≤ q) →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ (2 ^ a + 1) * t ∧
      p ≤ 526 * (a + 1) * (a + 4)) →
    (((2 ^ a + 1) * t).primeFactors.filter fun q => q ^ 2 ∣ ((2 ^ a + 1) * t)).card ≤ B →
    (((2 ^ a + 1) * t).primeFactors.filter fun q => ¬ q ^ 2 ∣ ((2 ^ a + 1) * t)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hr hs
  obtain ⟨B, hB⟩ := hr
  obtain ⟨C, hC⟩ := hs B
  refine ⟨B + C, ?_⟩
  intro a t ht he hq hp
  have h₁ := hB a t ht he hq hp
  have h₂ := hC a t ht he hq hp h₁
  have h := Finset.card_filter_add_card_filter_not
    (s := ((2 ^ a + 1) * t).primeFactors) (fun q => q ^ 2 ∣ ((2 ^ a + 1) * t))
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
