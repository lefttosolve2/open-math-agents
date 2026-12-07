import OMAReductions.R_oeis_a263319_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a263319_R1_H1_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n ≤ 1
    · interval_cases n <;> simp
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpos : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      simp [he] at hk
      omega
    have hsmall : k < n := by
      rw [hk]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
    have hind := ih k hsmall
    rw [hk]
    by_cases htwo : p = 2
    · subst p
      refine ⟨?_, ?_⟩
      · rcases Nat.even_or_odd k with he | ho
        · rw [Nat.totient_two_mul_of_even he]
          calc
            2 * k ≤ 2 * (2 * k.totient ^ 2) := Nat.mul_le_mul_left _ hind.1
            _ ≤ 2 * (2 * k.totient) ^ 2 := by nlinarith
        · rw [Nat.totient_two_mul_of_odd ho]
          exact Nat.mul_le_mul_left _ (hind.2 ho)
      · intro ho
        have hparity := Nat.odd_iff.mp ho
        omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_sq : p ≤ (p - 1) ^ 2 := by
        have hmul := Nat.mul_le_mul_left (p - 1) (show 2 ≤ p - 1 by omega)
        rw [pow_two]
        omega
      have hprod := Nat.pow_le_pow_left (Nat.totient_super_multiplicative p k) 2
      rw [Nat.totient_prime hp, mul_pow] at hprod
      refine ⟨?_, ?_⟩
      · calc
          p * k ≤ (p - 1) ^ 2 * (2 * k.totient ^ 2) := Nat.mul_le_mul hp_sq hind.1
          _ = 2 * ((p - 1) ^ 2 * k.totient ^ 2) := by ring
          _ ≤ 2 * (p*k).totient ^ 2 := Nat.mul_le_mul_left _ hprod
      · intro ho
        have hoddK : Odd k := by
          apply Nat.odd_iff.mpr
          have hparity := Nat.odd_iff.mp ho
          rw [Nat.mul_mod] at hparity
          have hb : k % 2 < 2 := Nat.mod_lt _ (by decide)
          by_contra h
          have he : k % 2 = 0 := by omega
          simp [he] at hparity
        exact (Nat.mul_le_mul hp_sq (hind.2 hoddK)).trans hprod
