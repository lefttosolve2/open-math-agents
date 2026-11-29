import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1

/-! Exact 2-adic valuation of `1 + p ^ e` when `e` is even or `p ≡ 1 (mod 4)`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1.H2 := by
  intro p e hp hp2 hcase
  have hodd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  have hpow4 : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, rfl⟩ | hp4
    · rw [show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
      have hsq4 : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h1 | h3
        · simp [sq, Nat.mul_mod, h1]
        · simp [sq, Nat.mul_mod, h3]
      rw [hsq4]
      simp
    · rw [Nat.pow_mod, hp4]
      simp
  have hmod4 : (1 + p ^ e) % 4 = 2 := by
    rw [Nat.add_mod, hpow4]
  have h2dvd : 2 ∣ 1 + p ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + p ^ e := fun h => by
    have : (1 + p ^ e) % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h)
    omega
  have hge : 1 ≤ (1 + p ^ e).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by positivity) h2dvd
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h2 =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr h2)
  omega
