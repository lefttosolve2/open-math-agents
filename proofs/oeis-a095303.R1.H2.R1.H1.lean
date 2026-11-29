import OMAReductions.R_oeis_a095303_R1_H2_R1

-- Step oeis-a095303.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a095303.R1.H2.R1

/-! y even and m >= 2 give 4 | y^m, so y^m + 2 = 2 mod 4, while squares are 0, 1 or 4 mod 8. -/

theorem OMA.a095303_sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize x % 8 = s at h ⊢
  interval_cases s <;> simp

theorem OMA.solution : OMA.R_oeis_a095303_R1_H2_R1.H1 := by
  intro x y m _ hev hm h
  obtain ⟨k, rfl⟩ := hev
  have h4 : 4 ∣ (k + k) ^ m := by
    have : (k + k) ^ 2 ∣ (k + k) ^ m := pow_dvd_pow _ hm
    exact Dvd.dvd.trans ⟨k ^ 2, by ring⟩ this
  obtain ⟨c, hc⟩ := h4
  rw [hc] at h
  have hx := OMA.a095303_sq_mod_eight x
  omega
