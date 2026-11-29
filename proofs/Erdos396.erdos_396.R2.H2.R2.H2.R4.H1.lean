import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H1
-- Credit: @trnorga

lemma OMA.dig (p n j : ℕ) (hp1 : 1 < p) (hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ≤ 2 * (n % p) ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p) := by
  induction j, hj using Nat.le_induction generalizing n with
  | base => exact Or.inl (by simpa using h)
  | succ j hj ih =>
    rw [Nat.mod_pow_succ] at h
    by_cases hd : p ≤ 2 * (n / p ^ j % p)
    · exact Or.inr ⟨j, hj, hd⟩
    · apply ih n
      have hq : 0 < p ^ j := pow_pos (by omega) j
      rw [pow_succ] at h
      nlinarith


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4.H1 := by
  intro n p hp hp2
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  constructor
  · rintro ⟨j, hj, h⟩
    rcases OMA.dig p n j hp.one_lt hj h with h1 | ⟨r, _, h1⟩
    · exact ⟨0, by simp; omega⟩
    · exact ⟨r, by omega⟩
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    have := Nat.zero_le (n % p ^ r)
    nlinarith [pow_pos hp.pos r]
