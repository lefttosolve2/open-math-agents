import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1

/-! Reduce the residue-class bound by tracking prime divisors of each shift. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R1

-- Shifts supported on two correspond to Mersenne primes.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Even a → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
      (S.filter fun p => p % 3 = 1 ∧ (1+p).primeFactors ⊆ {2}).card ≤ M

-- Count upper endpoints of internal divisibility relations.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Even a → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
      (S.filter fun p => p % 3 = 1 ∧ ∃ q ∈ S, q ∣ 1+p).card ≤ M

-- Every remaining shift needs an odd prime from c, with multiplicity
-- charged to c since no member of S divides that shift.
def H3 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1+p)) ∣ (2 * (2^a*c)) * ∏ p ∈ S, p →
    (S.filter fun p => ¬ (1+p).primeFactors ⊆ {2} ∧ ¬ ∃ q ∈ S, q ∣ 1+p).card ≤ c

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1.H2 := by
  intro mersenne internal external c odd powerful
  obtain ⟨M, hm⟩ := mersenne c odd powerful
  obtain ⟨N, hn⟩ := internal c odd powerful
  refine ⟨M + N + c, ?_⟩
  intro a S even large b u card range primes balance
  have hM := hm a S even large card range primes balance
  have hN := hn a S even large card range primes balance
  have hC := external c a S odd.pos (fun p hp => (primes p hp).1)
    (by rw [← balance]; exact dvd_mul_left _ _)
  let A := S.filter fun p => p % 3 = 1 ∧ (1+p).primeFactors ⊆ {2}
  let B := S.filter fun p => p % 3 = 1 ∧ ∃ q ∈ S, q ∣ 1+p
  let C := S.filter fun p => ¬ (1+p).primeFactors ⊆ {2} ∧ ¬ ∃ q ∈ S, q ∣ 1+p
  have cover : (S.filter fun p => p % 3 = 1) ⊆ (A ∪ B) ∪ C := by
    intro p hp
    obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hp
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, hs, hr, true_and]
    by_cases h : (1+p).primeFactors ⊆ {2}
    · exact Or.inl (Or.inl h)
    by_cases k : ∃ q ∈ S, q ∣ 1+p
    · exact Or.inl (Or.inr k)
    exact Or.inr ⟨h, k⟩
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le A B).trans (Nat.add_le_add hM hN)) hC))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R1
