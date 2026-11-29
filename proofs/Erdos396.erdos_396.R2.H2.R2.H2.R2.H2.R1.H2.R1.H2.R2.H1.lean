import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H1
  intro n p i hi hin hd
  obtain ⟨k, hk⟩ := hd
  have : n = i + p * k := by omega
  subst this
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
