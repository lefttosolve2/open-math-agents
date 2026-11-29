import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1

/-! Split the odd degree into its power of three and its factor coprime to three. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-- The successive cubic factors have only the ramified prime or primes congruent to one modulo three. -/
def H1 : Prop :=
  ∀ x a p : ℕ, p.Prime → p ∣ (x ^ (3 ^ a) + 1) / (x + 1) →
    padicValNat 3 (p + 1) = 0

/-- Bound the contribution from the part of the odd degree prime to three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    ∀ q ∈ n.primeFactors, ∀ k a d : ℕ, Odd d → ¬ 3 ∣ d →
    n.factorization q = 2 ^ k * (3 ^ a * d) →
    ∀ p : ℕ, p.Prime → Odd (n.factorization p) →
    p ∣ ((q ^ (2 ^ k)) ^ d + 1) / (q ^ (2 ^ k) + 1) →
    padicValNat 3 (p + 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  rintro hc ⟨B, hb⟩
  refine ⟨B, ?_⟩
  intro n hn hr q hq k m hm he p hp ho hdiv
  have hm0 : m ≠ 0 := by obtain ⟨t, ht⟩ := hm; omega
  obtain ⟨a, d, hd, ham⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
  rw [ham] at hm he
  have hod := (Nat.odd_mul.mp hm).2
  let x := q ^ (2 ^ k)
  have h₁ : x + 1 ∣ x ^ d + 1 := by
    simpa using hod.nat_add_dvd_pow_add_pow x 1
  have hodd : Odd (3 ^ a : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have h₂ : x ^ d + 1 ∣ (x ^ d) ^ (3 ^ a) + 1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow (x ^ d) 1
  have heq : q ^ n.factorization q = (x ^ d) ^ (3 ^ a) := by
    dsimp [x]
    rw [he, Nat.mul_comm (3 ^ a) d, pow_mul, pow_mul]
  rw [heq] at hdiv
  change p ∣ ((x ^ d) ^ (3 ^ a) + 1) / (x + 1) at hdiv
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have huv : p ∣ u * v := by
    simpa [hv, hu, Nat.mul_assoc] using hdiv
  rcases hp.dvd_mul.mp huv with h | h
  · apply hb n hn hr q hq k a d hod hd he p hp ho
    change p ∣ (x ^ d + 1) / (x + 1)
    simpa [hu] using h
  · have hz := hc (x ^ d) a p hp (by simpa [hv] using h)
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1
