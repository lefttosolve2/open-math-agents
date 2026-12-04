import OMAReductions.R_Dickson_infinite_cousin_primes_R1

/-!
# Infinitude of cousin primes from unbounded `6 * k + 1, 6 * k + 5` prime pairs

Proves `H1` of `Dickson.infinite_cousin_primes.R1`.
-/

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R1.H1 := by
  intro h
  refine Set.infinite_coe_iff.mpr (Set.infinite_of_forall_exists_gt fun N => ?_)
  obtain ⟨k, hkN, -, hp1, hp5⟩ := h (N + 1)
  refine ⟨6 * k + 1, ?_, by omega⟩
  exact ⟨Nat.prime_iff.mp hp1, by simpa [show 6 * k + 1 + 4 = 6 * k + 5 by omega] using Nat.prime_iff.mp hp5⟩
