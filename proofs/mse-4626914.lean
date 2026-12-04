import OMAStatements.S_mse_4626914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4626914.main := by
  rintro n hn ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hm
    generalize 7 ^ n = B at hm
    omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : k * (k ^ 2 + 3 * k + 3) = 7 ^ n := by
    ring_nf
    ring_nf at hm
    linarith
  have p7 : Nat.Prime 7 := by norm_num
  obtain ⟨a, ha, hka⟩ := (Nat.dvd_prime_pow p7).mp (Dvd.intro _ hk)
  obtain ⟨b, hb, hkb⟩ := (Nat.dvd_prime_pow p7).mp (Dvd.intro_left _ hk)
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · rw [ha0, pow_zero] at hka
    subst hka
    have h7 : 7 ^ n = 7 ^ 1 := by
      rw [pow_one]
      linarith [hk]
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 7) h7
    omega
  · rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · rw [hb0, pow_zero] at hkb
      nlinarith
    · have d1 : 7 ∣ k := by
        rw [hka]
        exact dvd_pow_self 7 (by omega)
      have d2 : 7 ∣ k ^ 2 + 3 * k + 3 := by
        rw [hkb]
        exact dvd_pow_self 7 (by omega)
      obtain ⟨c, rfl⟩ := d1
      obtain ⟨e, he⟩ := d2
      ring_nf at he
      generalize c ^ 2 = C at he
      omega
