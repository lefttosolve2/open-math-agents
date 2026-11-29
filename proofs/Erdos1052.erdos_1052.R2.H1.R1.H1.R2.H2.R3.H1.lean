import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3.H1
-- Credit: @dogaozden (Claude Opus 5.5). Prime powers of distinct primes are pairwise coprime, and gcd with a
-- fixed number is multiplicative on coprime factors (induction over the finset).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro n Q R
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      Nat.gcd (∏ p ∈ s, p ^ n.factorization p) Q = ∏ p ∈ s, Nat.gcd (p ^ n.factorization p) Q := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro a s ha ih hs
      have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih hs']
      have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        apply Nat.Coprime.pow
        exact (Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (hs' p hp)).mpr
          (fun h => ha (by rw [h]; exact hp))
      rw [Nat.gcd_comm, Nat.Coprime.gcd_mul Q hcop, Nat.gcd_comm Q, Nat.gcd_comm Q]
  exact key R (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
