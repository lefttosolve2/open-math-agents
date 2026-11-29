import OMAStatements.S_oeis_a228558

-- k is odd (mod 3) and at least 2; a factorization k = d e gives (17^d + 4^d)/21 as a proper divisor.

theorem OMA.solution : type_of% @OMA.S_oeis_a228558.main := by
  rintro k ⟨h, hp⟩
  obtain ⟨j, rfl⟩ | ho := Nat.even_or_odd k
  · simpa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, ← two_mul, pow_mul] using (dvd_trans ⟨7, rfl⟩ h : 3 ∣ _)
  by_contra hn
  obtain ⟨d, ⟨e, rfl⟩, hd, hdk⟩ := Nat.exists_dvd_of_not_prime2 (by by_contra!; interval_cases k <;> norm_num at *) hn
  rw [Nat.odd_mul] at ho
  exact Nat.not_prime_of_dvd_of_lt (Nat.div_dvd_div (ho.1.nat_add_dvd_pow_add_pow 17 4) (pow_mul 17 d e ▸ pow_mul 4 d e ▸ ho.2.nat_add_dvd_pow_add_pow _ _))
    (by grw [← hd] <;> norm_num) (Nat.div_lt_div_of_lt_of_dvd h (by gcongr <;> norm_num)) hp
