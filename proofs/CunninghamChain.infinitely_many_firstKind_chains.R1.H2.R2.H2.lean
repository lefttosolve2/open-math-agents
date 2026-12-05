import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2

-- Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H2: hypothesis H2 of reduction
-- CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2
-- Credit: @eraZnus
-- Euler's theorem: for an odd prime p, 2 is coprime to p, so 2 ^ φ(p) ≡ 1 (mod p) with φ(p) > 0.

theorem OMA.solution :
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2.H2 := by
  intro p hp hp2
  refine ⟨Nat.totient p, Nat.totient_pos.mpr hp.pos, Nat.ModEq.pow_totient ?_⟩
  exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
