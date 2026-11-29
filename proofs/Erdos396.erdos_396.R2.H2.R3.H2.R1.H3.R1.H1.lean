import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1.H1 := by
  intro n p i j hip hin hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hp : 0 < p := by omega
  have hn : n = p * c + i := by omega
  subst hn
  have e1 : (p * c + i) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have e2 : (p * c + i) / p = c := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hip, Nat.zero_add]
  have e3 : (p * c + i - i) / p = c := by
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left c hp]
  rw [e3, pow_succ', Nat.mod_mul, e1, e2, Nat.add_comm]
