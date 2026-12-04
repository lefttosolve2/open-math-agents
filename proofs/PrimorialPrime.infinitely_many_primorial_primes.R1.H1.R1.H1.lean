import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1
import Mathlib.Tactic
-- Step PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1.H1: hypothesis H1 of reduction PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1
-- Credit: @ehsanmok
-- Every prime is at least 2, so the product of the first n primes is at least 2^n > n. Given any bound B the
-- hypothesis yields n >= B + 1 with q = p_n# - 1 prime and q >= n > B; q + 1 = p_n# makes q a Kummer prime.

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, _, hp⟩ := h (B + 1)
  have hP : 2 ^ n ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
    have := Finset.pow_card_le_prod (Finset.range n) (fun i => Nat.nth Nat.Prime i) 2
      (fun i _ => (Nat.prime_nth_prime i).two_le)
    simpa using this
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨_, ⟨hp, n, ?_⟩, by omega⟩
  unfold Nat.kthPrimorial
  omega
