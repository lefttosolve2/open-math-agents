import OMAReductions.R_oeis_a114784_R3

-- Step oeis-a114784.R3.H1
-- Credit: @abulafia123

open OMA.S_oeis_a114784

-- A nonempty prefix preserves the divisor 2 or 5 and makes it proper.
private lemma composite_prefix {p k : ℕ} (hp : p = 2 ∨ p = 5) (hk : 1 ≤ k) :
    ¬ (prefixed k p).Prime := by
  have hpow : 10 ≤ 10 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hd : 10 ^ (Nat.digits 10 p).length = 10 := by
    rcases hp with rfl | rfl <;> decide
  unfold prefixed
  rw [hd]
  intro h
  have hdiv : p ∣ 2 * ((10 ^ k - 1) / 9) * 10 + p := by
    rcases hp with rfl | rfl <;> omega
  have := h.eq_one_or_self_of_dvd p hdiv
  omega

theorem OMA.solution : OMA.R_oeis_a114784_R3.H1 := by
  intro n hn h3
  constructor
  · rintro ⟨k, hk, h⟩
    have hp : prime n ≠ 2 ∧ prime n ≠ 5 :=
      ⟨fun he => composite_prefix (Or.inl he) hk h, fun he => composite_prefix (Or.inr he) hk h⟩
    exact ⟨fun he => hp.1 (he ▸ Nat.nth_prime_zero_eq_two),
      fun he => hp.2 (he ▸ Nat.nth_prime_two_eq_five)⟩
  · rintro ⟨h1, hne⟩
    have : n = 2 := by omega
    subst n
    refine ⟨1, le_rfl, ?_⟩
    rw [show prime 2 = 3 from Nat.nth_prime_one_eq_three]
    decide
