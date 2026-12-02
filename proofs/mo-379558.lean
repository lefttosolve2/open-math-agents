import OMAStatements.S_mo_379558

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hN hndvd a ha k r hNk _
  haveI : Fact N.Prime := ⟨hN⟩
  have ha0 : (a : ZMod N) ≠ 0 := by
    intro h0
    exact hndvd a ha ((ZMod.natCast_eq_zero_iff a N).mp h0)
  have hflt : (a : ZMod N) ^ (N - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hpow : ((a : ZMod N) ^ r) ^ (2 ^ k) = 1 := by
    rw [← pow_mul, mul_comm]
    have hsub : 2 ^ k * r = N - 1 := by omega
    rwa [hsub]
  have haux : ∀ k : ℕ, ∀ x : ZMod N, x ^ (2 ^ k) = 1 →
      x = 1 ∨ ∃ m < k, x ^ (2 ^ m) = -1 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      left
      simpa using hx
    | succ k ih =>
      intro x hx
      have hsq : (x ^ (2 ^ k)) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ]
        exact hx
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rcases ih x h1 with rfl | ⟨m, hm, hxm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, hxm⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hm1⟩
  rcases haux k ((a : ZMod N) ^ r) hpow with h1 | ⟨m, hm, hxm⟩
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1, sub_self]
  · right
    refine ⟨m, hm, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm, pow_mul, hxm, neg_add_cancel]
