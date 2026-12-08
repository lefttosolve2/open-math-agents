import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2

-- Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H2: hypothesis H2 of reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2
-- Credit: @markgoho

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2.H2 := by
  intro p hp h2
  refine ⟨p - 1, by omega, ?_⟩
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hp] at h
