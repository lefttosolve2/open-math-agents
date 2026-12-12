import OMAReductions.R_Mersenne_infinitely_many_mersenne_primes_R1

-- Step Mersenne.infinitely_many_mersenne_primes.R1.H1: hypothesis H1 of reduction Mersenne.infinitely_many_mersenne_primes.R1
-- Credit: @<handle>
-- H1 := (∀ N : ℕ, ∃ p : ℕ, max N 3 ≤ p ∧     ((2 : ℤ) ^ p - 1) ∣ ((fun x : ℤ => x ^ 2 - 2)^[p - 2] 4)) →   (Set.Infinite { p : ℕ | (mersenne p).Prime })

private lemma sZMod_eq_iter (p n : ℕ) :
    LucasLehmer.sZMod p n = (((fun x : ℤ => x ^ 2 - 2)^[n] 4 : ℤ) : ZMod (2 ^ p - 1)) := by
  induction n with
  | zero =>
    simp [LucasLehmer.sZMod]
  | succ n ih =>
    rw [Function.iterate_succ_apply', LucasLehmer.sZMod, ih]
    push_cast
    rfl

theorem OMA.solution : OMA.R_Mersenne_infinitely_many_mersenne_primes_R1.H1 := by
  intro h
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp, hdvd⟩ := h (N + 1)
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  have hNp : N < p := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_left _ _) hp)
  refine ⟨p, ?_, hNp⟩
  apply lucas_lehmer_sufficiency p (by omega)
  rw [LucasLehmerTest, lucasLehmerResidue, sZMod_eq_iter]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((2 ^ p - 1 : ℕ) : ℤ) = (2 : ℤ) ^ p - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rwa [hcast]
