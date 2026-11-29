import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1

-- Step BealConjecture.beal_conjecture.R3.H2.R1.H3: hypothesis H3 of reduction BealConjecture.beal_conjecture.R3.H2.R1
-- Credit: @josusanmartin
-- Sums of two fourth powers mod 13 never equal 7, 8 or 11, and 13 cannot divide c because 8 does not divide 12.

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H3 := by
  intro a b c r _ _ _ _ _ _ hq hm heq
  rw [← heq] at hm
  have hx : ∀ x : ℕ, x ^ 4 % 13 = 0 ∨ x ^ 4 % 13 = 1 ∨ x ^ 4 % 13 = 3 ∨ x ^ 4 % 13 = 9 := by
    intro x
    rw [Nat.pow_mod]
    have : x % 13 < 13 := Nat.mod_lt _ (by norm_num)
    interval_cases x % 13 <;> simp
  rcases hm with h0 | h
  · rw [heq] at h0
    have hd : 13 ∣ c ^ r := Nat.dvd_of_mod_eq_zero h0
    have := hq 13 (by norm_num) ((Nat.prime_iff.mp (by norm_num : Nat.Prime 13)).dvd_of_dvd_pow hd)
    norm_num at this
  · rw [Nat.add_mod] at h
    rcases hx a with ha | ha | ha | ha <;> rcases hx b with hb | hb | hb | hb <;> rw [ha, hb] at h <;> omega
