import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro n p i r hip hin h
  obtain ⟨c, hc⟩ := h
  have hp : 0 < p := by omega
  have hn : n = i + p * c := by omega
  have e1 : n / p = c := by
    rw [hn, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hip, Nat.zero_add]
  rw [pow_succ', ← Nat.div_div_eq_div_mul, e1, hc, Nat.mul_div_cancel_left c hp]
