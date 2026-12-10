import OMAStatements.S_mse_4499061
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  obtain ⟨k, hk⟩ : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · exact h
  have hk1 : 1 ≤ k := by have := hp.two_le; omega
  subst hk
  dsimp only
  have e1 : (2 * k + 1 - 1) = 2 * k := by omega
  have e2 : 2 * k / 2 = k := by omega
  rw [e1, e2]
  obtain ⟨z, hz⟩ : ∃ z, 2 ^ k = z + 1 :=
    ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  have hev : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rw [hz] at hev
  have hz2 : z % 2 = 1 := by omega
  have h1 : 2 ^ (2 * k + 1) = 2 * ((z + 1) * (z + 1)) := by rw [← hz]; ring
  have h3 : 2 ^ (2 * k) = (z + 1) * (z + 1) := by rw [← hz]; ring
  rw [h1, h3, hz]
  have e3 : z + 1 + 1 = z + 2 := by ring
  have e4 : z + 1 - 1 = z := by omega
  rw [e3, e4]
  have hX : (z + 1) * (z + 1) = z * z + 2 * z + 1 := by ring
  have hY : (z + 2) * z = z * z + 2 * z := by ring
  refine ⟨by omega, by omega, ?_⟩
  have hd1 : Nat.gcd (z + 2) z ∣ z + 2 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (z + 2) z ∣ z := Nat.gcd_dvd_right _ _
  have hd3 : Nat.gcd (z + 2) z ∣ 2 := (Nat.dvd_add_right hd2).1 hd1
  rcases (Nat.dvd_prime Nat.prime_two).1 hd3 with h | h
  · exact h
  · exfalso
    rw [h] at hd2
    omega