import OMAReductions.R_oeis_a095303_R1_H2_R1

-- Step oeis-a095303.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a095303.R1.H2.R1

/-! m even: x^2 - (y^(m/2))^2 = 2 has no solution. m odd: y^2 = 1 mod 8 gives y^m = y mod 8, so y^m + 2 is 3, 5 or 7 mod 8 when y mod 8 is 1, 3 or 5, never a square. -/

theorem OMA.a095303_sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize x % 8 = s at h ⊢
  interval_cases s <;> simp

theorem OMA.solution : OMA.R_oeis_a095303_R1_H2_R1.H2 := by
  intro x y m hy hodd hcase h
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hz : 1 ≤ y ^ t := Nat.one_le_pow _ _ (by omega)
    have e : x ^ 2 = (y ^ t) ^ 2 + 2 := by rw [h, ← pow_mul]; ring_nf
    rcases Nat.lt_or_ge (y ^ t) x with hlt | hge
    · have : (y ^ t + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hlt 2
      nlinarith
    · have : x ^ 2 ≤ (y ^ t) ^ 2 := Nat.pow_le_pow_left hge 2
      omega
  · have h7 : y % 8 ≠ 7 := by
      rcases hcase with h7 | hev
      · exact h7
      · exact absurd hev (Nat.not_even_iff_odd.mpr ⟨t, rfl⟩)
    have hy2 : y ^ 2 % 8 = 1 := by
      rw [Nat.pow_mod]
      have hr : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have ho : y % 2 = 1 := Nat.odd_iff.mp hodd
      have : y % 8 % 2 = 1 := by omega
      generalize y % 8 = s at hr this ⊢
      interval_cases s <;> simp_all
    have hym : y ^ (2 * t + 1) % 8 = y % 8 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hy2]
      simp
    have hx := OMA.a095303_sq_mod_eight x
    have ho : y % 2 = 1 := Nat.odd_iff.mp hodd
    omega
