import OMAReductions.R_mo_336352_R2

theorem OMA.solution : OMA.R_mo_336352_R2.H2 := by
  intro n b d hb hd hdvd1 hdvd2
  obtain ⟨c0, hc⟩ := hdvd1
  obtain ⟨a0, ha⟩ := hdvd2
  have h1 : 1 ≤ 4 * b := by omega
  have ha0 : 0 < a0 := by
    rcases Nat.eq_zero_or_pos a0 with h | h
    · subst h
      simp only [Nat.mul_zero] at ha
      omega
    · exact h
  have hc0 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · subst h
      simp only [Nat.mul_zero] at hc
      omega
    · exact h
  have h4 : ((4 * b - 1 : ℕ) : ℤ) = 4 * (b : ℤ) - 1 := by
    first
      | omega
      | (rw [Nat.cast_sub h1]; push_cast; ring)
      | (rw [Nat.cast_sub h1]; norm_num)
  have haZ : (d : ℤ) + b = (4 * (b : ℤ) - 1) * a0 := by
    have e : ((d + b : ℕ) : ℤ) = (((4 * b - 1) * a0 : ℕ) : ℤ) := by rw [ha]
    rw [Nat.cast_mul, h4, Nat.cast_add] at e
    exact e
  have hcZ : (n : ℤ) ^ 2 + b = d * c0 := by exact_mod_cast hc
  refine ⟨a0, c0, by exact_mod_cast ha0, by exact_mod_cast hc0, ?_⟩
  linear_combination hcZ + (c0 : ℤ) * haZ
