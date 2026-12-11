import OMAReductions.R_mo_144208_R1

theorem OMA.solution : OMA.R_mo_144208_R1.H3 := by
  intro a b c ha hb hc heq
  rcases lt_or_ge b 3 with hb3 | hb3
  · obtain rfl : b = 2 := by omega
    rcases lt_or_ge a 2 with ha2 | ha2
    · obtain rfl : a = 1 := by omega
      rcases lt_or_ge c 4 with hc4 | hc4
      · obtain rfl : c = 3 := by omega
        rfl
      · have : 4 ^ 4 ≤ 4 ^ c := Nat.pow_le_pow_right (by decide) hc4
        norm_num at this heq
        linarith [Nat.le_add_left (4 ^ c) (1 + 2 ^ c + 3 ^ c)]
    · have h1 : ∀ n ≥ 2, 1 + 2 ^ n + 3 ^ n < 4 ^ n := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k _ ih => rw [pow_succ, pow_succ, pow_succ]; omega
      have h2 : (1 + 2 ^ a + 3 ^ a + 4 ^ a) ^ 2 < (2 * 4 ^ a) ^ 2 :=
        Nat.pow_lt_pow_left (by have := h1 a ha2; omega) (by decide)
      have h3 : (2 * 4 ^ a) ^ 2 = 4 ^ (2 * a + 1) := by rw [pow_succ 4, pow_mul']; ring
      have h4 : 4 ^ (2 * a + 1) ≤ 4 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
      linarith [Nat.le_add_left (4 ^ c) (1 + 2 ^ c + 3 ^ c)]
  · exfalso
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb3
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ c by nlinarith)
    have h2 : 2 ∣ 1 + 2 ^ (a + 1) + 3 ^ (a + 1) + 4 ^ (a + 1) :=
      Nat.dvd_of_mod_eq_zero (by simp [pow_succ, Nat.add_mod, Nat.mul_mod, Nat.pow_mod])
    have h8 : 8 ∣ 1 + 2 ^ (c + 3) + 3 ^ (c + 3) + 4 ^ (c + 3) :=
      heq ▸ (by rw [pow_add]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h2 3) _)
    have hmod : (1 + 3 ^ (c + 3)) % 8 = 0 := by
      have : 1 + 2 ^ (c + 3) + 3 ^ (c + 3) + 4 ^ (c + 3) =
          1 + 3 ^ (c + 3) + 8 * (2 ^ c + 8 * 4 ^ c) := by ring
      omega
    have hdiv := Nat.div_add_mod (c + 3) 2
    rcases Nat.mod_two_eq_zero_or_one (c + 3) with h | h <;>
    · rw [← hdiv, h, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at hmod
      norm_num at hmod
