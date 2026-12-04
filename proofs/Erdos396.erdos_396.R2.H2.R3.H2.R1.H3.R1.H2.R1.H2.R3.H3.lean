import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3
-- Credit: @benfavre
-- H3 := ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H3 := by
  intro n p i hip hin hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hn : n = i + p * k := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
