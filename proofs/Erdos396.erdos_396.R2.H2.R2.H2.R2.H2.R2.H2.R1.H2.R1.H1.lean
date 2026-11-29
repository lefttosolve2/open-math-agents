import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1
  intro n p i h
  subst h
  rw [show n - n % p = p * (n / p) by have := Nat.div_add_mod n p; omega]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [Nat.mul_div_cancel_left _ hp]
