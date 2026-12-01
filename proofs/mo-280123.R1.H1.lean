import OMAReductions.R_mo_280123_R1

-- Credit: @4399-png

theorem OMA.solution : OMA.R_mo_280123_R1.H1 := by
  rintro m n k hm hn ⟨a, b, ha, hb, rfl, hp, htwo⟩
  let d := Nat.gcd (a + b) (m + n)
  have hsum : d ∣ a + b := Nat.gcd_dvd_left _ _
  have hcoeff : d ∣ m + n := Nat.gcd_dvd_right _ _
  have hdiv : d ∣ m * a ^ 2 + n * b ^ 2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hsum (2 * m * b))).2
    rw [show m * a ^ 2 + n * b ^ 2 + 2 * m * b * (a + b) =
        (m * (a + b)) * (a + b) + (m + n) * b ^ 2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right hsum _) (dvd_mul_of_dvd_left hcoeff _)
  rcases (Nat.dvd_prime hp).1 hdiv with h | h
  · exact h
  · have hle := Nat.le_of_dvd (by omega : 0 < a + b) hsum
    have hbound : a ^ 2 + b ^ 2 ≤ m * a ^ 2 + n * b ^ 2 :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ hm) (Nat.le_mul_of_pos_left _ hn)
    have hlt : a + b < m * a ^ 2 + n * b ^ 2 := by
      by_cases hab : a = 1 ∧ b = 1
      · omega
      · rcases (show 1 < a ∨ 1 < b by omega) with hbig | hbig
        · exact lt_of_lt_of_le (add_lt_add_of_lt_of_le
            (lt_self_pow₀ hbig (by decide : 1 < (2 : ℕ))) (Nat.le_self_pow (by decide) b)) hbound
        · exact lt_of_lt_of_le (add_lt_add_of_le_of_lt
            (Nat.le_self_pow (by decide) a) (lt_self_pow₀ hbig (by decide : 1 < (2 : ℕ)))) hbound
    omega
