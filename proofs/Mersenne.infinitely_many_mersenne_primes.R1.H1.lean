import OMAReductions.R_Mersenne_infinitely_many_mersenne_primes_R1

theorem OMA.solution : OMA.R_Mersenne_infinitely_many_mersenne_primes_R1.H1 := fun h =>
  Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨p, hp, d⟩ := h (N + 1)
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    refine ⟨k + 2, lucas_lehmer_sufficiency _ (by omega) ?_, by omega⟩
    have e : ∀ k, (fun x : ℤ => x ^ 2 - 2)^[k] 4 = LucasLehmer.s k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
    change LucasLehmer.sZMod (k + 2) (k + 2 - 2) = 0
    rw [LucasLehmer.sZMod_eq_s, ZMod.intCast_zmod_eq_zero_iff_dvd, ← e,
      Nat.cast_sub Nat.one_le_two_pow]
    simpa using d
