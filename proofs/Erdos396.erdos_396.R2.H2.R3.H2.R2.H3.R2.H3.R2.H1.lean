import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2.H1 := by
  intro n p i r hp hip hin hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hdiv : n / p = c := by
    have hn : n = p * c + i := by omega
    rw [hn, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hip, add_zero]
  have hc_eq : (n - i) / p = c := by
    rw [hc, Nat.mul_div_cancel_left c hp.pos]
  rw [show r + 1 = 1 + r by omega, pow_add, pow_one, ← Nat.div_div_eq_div_mul, hdiv, hc_eq]
