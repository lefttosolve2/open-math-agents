import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1

-- Cancel common factors of x and c, then expand the largest remaining
-- odd numerator prime q into q+1. Process primes in decreasing order.
-- The maximal ordinary test saturates each expansion and takes the
-- identity value at discarded denominator primes. The marked tests
-- saturate the same expansions and count how often each prime occurs.
def H1 : Prop :=
  ∀ c x : ℕ, 0 < c → 0 < x →
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
      (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) →
      f x ≤ 2 * f c * x) →
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
      (∀ q, Nat.Prime q → 3 ≤ q →
        g q ≤ (if q = r then 2 else 1) * g (1+q)) →
      g x ≤ 2 * g c) →
    ∃ (s : Finset ℕ) (a d : ℕ), 0 < d ∧
      (∀ q ∈ s, Nat.Prime q ∧ 3 ≤ q) ∧
      x * d * (∏ q ∈ s, (1+q)) = c * 2^a * s.prod id ∧
      2^a ≤ 2 * d * x

-- Bound the cyclotomic indices admitting a squarefree product of
-- shifted-prime ratios that balances the quotient against a power of two.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, ∃ B : ℕ, ∀ p : ℕ, p.Prime → Odd p →
      let x := (2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)
      Squarefree x →
      ∀ (s : Finset ℕ) (a d : ℕ), 0 < d →
        (∀ q ∈ s, Nat.Prime q ∧ 3 ≤ q) →
        x * d * (∏ q ∈ s, (1+q)) = c * 2^a * s.prod id →
        2^a ≤ 2 * d * x → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1.H3 := by
  intro extract bound c hc hpow k
  obtain ⟨B, hB⟩ := bound c hc hpow k
  apply (Set.finite_Iic B).subset
  intro p hp
  obtain ⟨hprime, hodd, hsq, hf, hg⟩ := hp
  have hpos : 0 < ((2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)) := by
    apply Nat.div_pos _ (by positivity)
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ hodd.pos)) 1
  obtain ⟨s, a, d, hd, hs, heq, hsize⟩ := extract c _ hc.pos hpos hf hg
  exact hB p hprime hodd hsq s a d hd hs heq hsize

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1
