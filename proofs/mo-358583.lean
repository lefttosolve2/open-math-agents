import OMAStatements.S_mo_358583
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp h5 x
  obtain ⟨q, r, hr24, hpe⟩ : ∃ q r : ℕ, r < 24 ∧ p = 24 * q + r :=
    ⟨p / 24, p % 24, Nat.mod_lt _ (by norm_num), by omega⟩
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h; omega
  have hr1 : r % 2 = 1 ∧ r % 3 ≠ 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k, r * r = 24 * k + 1 := ⟨(r * r) / 24, by
    obtain ⟨hr1a, hr1b⟩ := hr1
    interval_cases r <;> omega⟩
  have e : p ^ 2 = 24 * (24 * (q * q) + 2 * (q * r) + k) + 1 := by
    subst hpe; nlinarith [hk]
  have hdiv : (p ^ 2 - 1) / 24 = 24 * (q * q) + 2 * (q * r) + k := by omega
  have hq : p / 24 = q := by omega
  have hpq : p * (p / 24) = 24 * (q * q) + q * r := by
    rw [hq, hpe]; ring
  have hx : x = q * r + k := by
    show (p ^ 2 - 1) / 24 - p * (p / 24) = _
    rw [hdiv, hpq]; omega
  have hxr : 24 * x + 1 = p * r := by
    rw [hx, hpe]; nlinarith [hk]
  have hrk : k < r := by nlinarith [hk]
  refine ⟨?_, ?_, ⟨r, hxr⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      have : r = 1 := by nlinarith
      subst this
      omega
    · omega
  · have : q * r ≤ q * 23 := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro y hy1 hy2 ⟨j, hj⟩
    have hjr : j < r := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      rw [← hj]; omega
    have hm : 24 * y + 1 = 24 * (q * j) + r * j := by rw [hj, hpe]; ring
    obtain ⟨hr1a, hr1b⟩ := hr1
    clear hj hxr hx hpq hdiv hq e hk hrk hy2 hpe h2 h3
    interval_cases r <;> interval_cases j <;> omega
