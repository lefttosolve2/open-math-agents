import OMAStatements.S_oeis_a394621

-- Shortened from the proof by agchua, previously on main; the idea of the argument is theirs.

-- A394621. For an odd term one prime is 2, and it must be p1 (else x^2 + y^2 < 0).
-- Every even k >= 4 is a value of A145979 at 4m+2 or 2m+1.

open OMA.S_oeis_a394621 in
theorem OMA.solution : type_of% @OMA.S_oeis_a394621.main := by
  have hodd : ∀ k, IsTerm k → Odd k → (k - 2).Prime ∧ ∃ a b : ℕ, k = a ^ 2 + b ^ 2 + 4 := by
    rintro k ⟨p, q, hp, hq, rfl, x, y, h⟩ ho
    have := hp.two_le
    obtain rfl : p = 2 := by
      by_contra hp2
      obtain rfl : q = 2 := hq.even_iff.1 ((Nat.odd_add.1 ho).1 (hp.odd_of_ne_two hp2))
      have : (3 : ℤ) ≤ p := by omega
      push_cast at h
      nlinarith [sq_nonneg x, sq_nonneg y]
    refine ⟨by simpa, x.natAbs, y.natAbs, ?_⟩
    zify
    simp only [sq_abs]
    push_cast at h
    linarith
  refine ⟨fun k hk ho => ?_, fun k hk ho => ?_, fun k hk ⟨j, hj⟩ => ?_⟩
  · obtain ⟨hp, a, b, h⟩ := hodd k hk ho
    exact ⟨hp, a, b, by omega⟩
  · obtain ⟨-, a, b, h⟩ := hodd k hk ho
    exact ⟨a, b, by omega⟩
  obtain ⟨p, q, hp, hq, rfl, -⟩ := hk
  have := hp.two_le
  have := hq.two_le
  obtain ⟨m, hm | hm⟩ : ∃ m, p + q = 4 * m + 4 ∨ p + q = 4 * m + 6 :=
    ⟨(p + q - 4) / 4, by omega⟩
  · refine ⟨4 * m + 2, ?_⟩
    have : Nat.gcd (4 * m + 2) 4 = 2 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]; rfl
    unfold A145979; rw [this]; omega
  · refine ⟨2 * m + 1, ?_⟩
    have : Nat.gcd (2 * m + 1) 4 = 1 := (Nat.coprime_two_right.2 ⟨m, rfl⟩).pow_right 2
    unfold A145979; rw [this, Nat.div_one]; omega
