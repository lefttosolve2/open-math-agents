import OMAStatements.S_oeis_a243050

open OMA.S_oeis_a243050

theorem OMA.solution : type_of% @OMA.S_oeis_a243050.main := by
  intro k hk
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  have hpow : 0 < (2 : ℕ) ^ ((2 : ℕ) ^ k) := by positivity
  refine ⟨by unfold fermat; omega, hk, ?_, ?_⟩
  · unfold fermat
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine ⟨2 ^ l, ?_⟩
    rw [hl, pow_succ]
    omega
  · have hneg : (2 : ZMod (fermat k)) ^ ((2 : ℕ) ^ k) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      have hcast : ((2 ^ (2 ^ k) : ℕ) : ZMod (fermat k)) =
          (2 : ZMod (fermat k)) ^ ((2 : ℕ) ^ k) := by norm_cast
      rw [← hcast, ← Nat.cast_one, ← Nat.cast_add]
      exact ZMod.natCast_self (fermat k)
    have hunit : (2 : ZMod (fermat k)) ^ ((2 : ℕ) ^ (k + 1)) = 1 := by
      rw [pow_succ (2 : ℕ) k, pow_mul, hneg]
      ring
    obtain ⟨e, he, horder⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp
      (orderOf_dvd_of_pow_eq_one hunit)
    have hb : ∀ i : ℕ, i + 1 ≤ (2 : ℕ) ^ i := by
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ]; omega
    refine ⟨2 ^ k - e, ?_⟩
    rw [horder, ← pow_add]
    unfold fermat
    rw [Nat.add_sub_cancel, Nat.add_sub_of_le (he.trans (hb k))]
