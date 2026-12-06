import OMAStatements.S_mse_4499061

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h₂
  dsimp only
  have hodd : Odd p := hp.odd_of_ne_two h₂
  have hp3 : 3 ≤ p := by
    have h2le := hp.two_le
    omega
  set k := (p - 1) / 2 with hk_def
  have hp_eq : p = 2 * k + 1 := by
    rcases hodd with ⟨r, rfl⟩
    omega
  have hk1 : 1 ≤ k := by omega
  set m := 2 ^ k with hm_def
  have hm2 : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
    omega
  have hm_even : 2 ∣ m := by
    rw [hm_def]
    exact dvd_pow_self 2 (by omega)
  have hpow1 : 2 ^ (p - 1) = m ^ 2 := by
    have : p - 1 = 2 * k := by omega
    rw [this, pow_mul', hm_def]
  have hpow2 : 2 ^ p = 2 * m ^ 2 := by
    rw [hp_eq, pow_succ', pow_mul', hm_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpow2, hpow1]
    have hm_sq : 1 ≤ m ^ 2 := by nlinarith
    have h0 : 1 ≤ 2 * m ^ 2 := by omega
    have h1 : 1 ≤ m := by omega
    have h2 : m ^ 2 ≤ 2 * m ^ 2 - 1 := by omega
    zify [h0, h1, h2]
    ring
  · omega
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (m + 1) (m - 1) ∣ m + 1 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (m + 1) (m - 1) ∣ m - 1 := Nat.gcd_dvd_right _ _
    have hd : Nat.gcd (m + 1) (m - 1) ∣ 2 := by
      have hsub : (m + 1) - (m - 1) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hd1 hd2
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact h
    · exfalso
      rw [h] at hd1
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right hm_even).mp hd1
      omega
