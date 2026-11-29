import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1_H2_R1

-- A primitive divisor of x raised to 2*p^k minus one, with
-- x = q^(a/p^k), has order 2*p^k for x. The cutoff skips exponent six.
def H1 : Prop :=
  ∀ p q a k : ℕ, p.Prime → p ≠ 2 → q.Prime → 0 < a →
    2 ≤ k → p ^ k ∣ a → ∃ r : ℕ, r.Prime ∧ r ∣ 1 + q ^ a ∧
      p ^ k ∣ orderOf (q : ZMod r)

-- Bound the p-part of the orders witnessed by prime divisors of one
-- local unitary divisor sum.
def H2 : Prop :=
  ∀ p : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, p ∣ 1 + q ^ n.factorization q →
      ∀ r : ℕ, r.Prime → r ∣ 1 + q ^ n.factorization q →
        ∀ k : ℕ, p ^ k ∣ orderOf (q : ZMod r) → k ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1.H2 := by
  intro hprim horder p
  obtain ⟨C, hC⟩ := horder p
  refine ⟨max 1 C, ?_⟩
  intro n hn hfour hp hodd hrep q hq hd
  let a := n.factorization q
  let k := a.factorization p
  change k ≤ max 1 C
  by_cases hk : 2 ≤ k
  · have ha : 0 < a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    obtain ⟨r, hr, hdiv, hord⟩ := hprim p q a k (Nat.prime_of_mem_primeFactors hp)
      hodd (Nat.prime_of_mem_primeFactors hq) ha hk (Nat.ordProj_dvd a p)
    exact (hC n hn hfour hp hodd hrep q hq hd r hr hdiv k hord).trans (le_max_right ..)
  · omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1_H2_R1
