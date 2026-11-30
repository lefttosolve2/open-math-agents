import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3
-- Credit: @danfoinfo-sketch
-- H2 := ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro n p i h
  subst h
  have hd : n - n % p = p * (n / p) := by
    have := Nat.div_add_mod n p
    omega
  rw [hd]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simp
  · exact Nat.mul_div_cancel_left _ hp

