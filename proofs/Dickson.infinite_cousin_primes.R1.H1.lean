import OMAReductions.R_Dickson_infinite_cousin_primes_R1

-- Step Dickson.infinite_cousin_primes.R1.H1: hypothesis H1 of reduction Dickson.infinite_cousin_primes.R1
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R1.H1 := by
  intro h
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨k, hk, _, h1, h5⟩ := h a
  refine ⟨6 * k + 1, ⟨Nat.prime_iff.mp h1, ?_⟩, by omega⟩
  have : 6 * k + 1 + 4 = 6 * k + 5 := by ring
  rw [this]
  exact Nat.prime_iff.mp h5
