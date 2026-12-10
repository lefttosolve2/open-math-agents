import OMAStatements.S_oeis_a243050

theorem OMA.solution : type_of% @OMA.S_oeis_a243050.main := by
  intro k hk
  unfold OMA.S_oeis_a243050.isMember
  set n := OMA.S_oeis_a243050.fermat k with hn
  have hn' : n = 2 ^ (2 ^ k) + 1 := rfl
  have hpow : 2 ≤ 2 ^ (2 ^ k) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hfact : Fact (2 < n) := ⟨by omega⟩
  have h2 : (2 : ZMod n) ^ (2 ^ k) = -1 := by
    have h0 : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod n) = 0 := by
      rw [← hn']; exact ZMod.natCast_self n
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hord : orderOf (2 : ZMod n) = 2 ^ (k + 1) := by
    apply orderOf_eq_prime_pow
    · rw [h2]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, h2, neg_one_sq]
  refine ⟨by omega, hk, ?_, 2 ^ k - (k + 1), ?_⟩
  · rw [hn']
    exact (Nat.even_pow.mpr ⟨even_two, by positivity⟩).add_one
  · rw [hord, ← pow_add, hn', Nat.add_sub_cancel]
    congr 1
    have := Nat.lt_two_pow_self (n := k)
    omega
