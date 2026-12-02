import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2
-- Credit: @ChinesePrince07
-- H2 := ∀ n p i : ℕ, i ≤ n → p ∣ n - i → p ≤ 2 * ((n - i) / p) → p ^ 2 ≤ 2 * n

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H2 := by
  intro n p i _ hdvd hle
  obtain ⟨q, hq⟩ := hdvd
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simp
  · rw [hq, Nat.mul_div_cancel_left q hp] at hle
    calc p ^ 2 = p * p := by ring
      _ ≤ p * (2 * q) := Nat.mul_le_mul_left p hle
      _ = 2 * (n - i) := by rw [hq]; ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.sub_le n i)
