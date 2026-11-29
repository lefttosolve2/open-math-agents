import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H1 := by
  classical
  intro n Q
  have split (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      Nat.gcd (∏ p ∈ s, p ^ n.factorization p) Q =
        ∏ p ∈ s, Nat.gcd (p ^ n.factorization p) Q := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hsub : s ⊆ n.primeFactors := (Finset.subset_insert p s).trans hs
      have hcop : Nat.Coprime (p ^ n.factorization p) (∏ q ∈ s, q ^ n.factorization q) := by
        refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
        exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hs (by simp)))
          (Nat.prime_of_mem_primeFactors (hsub hq)) (fun heq => hp (heq ▸ hq))
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ← ih hsub]
      simpa only [Nat.gcd_comm Q] using hcop.gcd_mul Q
  exact split _ (Finset.filter_subset _ _)
